/-
Additive functions on the objects of `Rep_q(G)` depend only on the character.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.SmallImage
import Canon.Lemmas.StatementNotions.GenusOne.RepCharacter
import Canon.Lemmas.StatementNotions.SmallHopf.Irreducible
import Canon.Lemmas.Tilting.General.MaximalWeight
import Canon.Lemmas.Tilting.Ribbon.WeylSpan

/-!
# Additive functions

A function on the objects of finite rank of `Rep_q(G)` that is additive on short exact sequences is
a linear function of the character.  The characters span the invariant functions on the torus.

* `StatementNotions.GenusOne.exists_generated`: the subobject that a highest vector generates.
* `StatementNotions.GenusOne.IsAdditive`: additive functions.
* `StatementNotions.GenusOne.IsAdditive.exists_linearMap`: they are functions of the character.
* `StatementNotions.GenusOne.mem_span_of_dominant`: invariant functions are combinations of any ones
  that have all the dominant weights as highest weights.
* `StatementNotions.GenusOne.mem_span_repCharacter`: the span of the characters.
-/

open CategoryTheory QuantumGroup ChainFactorization
open StatementNotions.SmallHopf (weight_le_weightSpace)

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- A highest vector generates a subobject with the `F_i^(r)`. -/
private theorem exists_generated_aux {V : FreeLusztigRep G ℂ q} {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) (hv0 : v ≠ 0)
    (hE : ∀ i (r : ℕ), r ≠ 0 → V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i r) v = 0) :
    ∃ T : Submodule ℂ V.obj.V, v ∈ T ∧ (∀ a, ∀ u ∈ T, V.obj.ρ a u ∈ T) ∧
      (∀ y, ∀ u ∈ T, V.obj.proj y u ∈ T) ∧
      ∀ P : Submodule ℂ V.obj.V, v ∈ P →
        (∀ i r, ∀ u ∈ P, V.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i r) u ∈ P) → T ≤ P := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let σ := V.obj.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum ℂ q)
  have hσE (i : I) (r : ℕ) : σ (RestrictedUq.E _ ℂ q i r) =
      V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i r) :=
    congrArg V.obj.ρ (RestrictedUq.ofRootLattice_E ..)
  have hσF (i : I) (r : ℕ) : σ (RestrictedUq.F _ ℂ q i r) =
      V.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i r) :=
    congrArg V.obj.ρ (RestrictedUq.ofRootLattice_F ..)
  let word (L : List (I × ℕ)) : V.obj.V :=
    L.foldr (fun p w ↦ V.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q p.1 p.2) w) v
  let T := Submodule.span ℂ (Set.range word)
  have hT (i : I) (r : ℕ) (w : V.obj.V) (hw : w ∈ T) :
      V.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i r) w ∈ T := by
    refine (Submodule.span_le (p := T.comap (V.obj.ρ (RestrictedUq.F _ ℂ q i r)))).2 ?_ hw
    rintro _ ⟨L, rfl⟩
    exact Submodule.subset_span ⟨(i, r) :: L, rfl⟩
  have hmin (P : Submodule ℂ V.obj.V) (hvP : v ∈ P)
      (hP : ∀ i r, ∀ u ∈ P, V.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i r) u ∈ P) : T ≤ P := by
    rw [Submodule.span_le]
    rintro _ ⟨L, rfl⟩
    induction L with
    | nil => exact hvP
    | cons p L ih => exact hP _ _ _ ih
  have hwt (L) : ∃ y, word L ∈ V.obj.weight y := by
    induction L with
    | nil => exact ⟨x, hv⟩
    | cons p L ih =>
      obtain ⟨y, hy⟩ := ih
      exact ⟨_, V.obj.F_mem p.1 p.2 y _ hy⟩
  obtain ⟨-, f, hf, hfv⟩ := Tilting.isDominant_and_exists_isRepHom_weylModule G.cartan q
    G.isFiniteType (weight_le_weightSpace V.obj x hv) hv0 fun i r hr ↦ by
      rw [← hE i r hr, ← hσE]
  have hfT : LinearMap.range f = T := by
    refine le_antisymm ?_ (hmin _ ⟨_, hfv⟩ fun i r u ⟨z, hz⟩ ↦
      ⟨_, (hf.apply (RestrictedUq.F _ ℂ q i r) z).trans (by rw [hz, ← hσF])⟩)
    rintro _ ⟨z, rfl⟩
    have h : T.comap f = ⊤ := Tilting.WeylModule.eq_top_of_forall_F_apply_mem _ q _
      (by rw [Submodule.mem_comap, hfv]; exact Submodule.subset_span ⟨[], rfl⟩) fun i r z hz ↦ by
        rw [Submodule.mem_comap, hf.apply]
        exact (hσF i r).symm ▸ hT i r _ hz
    exact (h ▸ Submodule.mem_top : z ∈ T.comap f)
  refine ⟨T, Submodule.subset_span ⟨[], rfl⟩, fun a u hu ↦ ?_, fun y u hu ↦ ?_, hmin⟩
  · refine RestrictedUq.map_mem_of_generators _ _ _ V.obj.ρ T (fun i n w hw ↦ ?_) hT
      (fun μ w hw ↦ ?_) a hu
    · rw [← hσE]
      rw [← hfT] at hw ⊢
      obtain ⟨z, rfl⟩ := hw
      exact ⟨_, hf.apply _ _⟩
    · refine (Submodule.span_le (p := T.comap (V.obj.ρ (RestrictedUq.K _ ℂ q μ)))).2 ?_ hw
      rintro _ ⟨L, rfl⟩
      obtain ⟨y, hy⟩ := hwt L
      change V.obj.ρ _ _ ∈ T
      rw [V.obj.K_apply μ y _ hy]
      exact T.smul_mem _ (Submodule.subset_span ⟨L, rfl⟩)
  · refine (Submodule.span_le (p := T.comap (V.obj.proj y))).2 ?_ hu
    rintro _ ⟨L, rfl⟩
    obtain ⟨z, hz⟩ := hwt L
    change V.obj.proj y _ ∈ T
    obtain rfl | h := eq_or_ne z y
    · rw [V.obj.proj_of_mem hz]
      exact Submodule.subset_span ⟨L, rfl⟩
    · rw [V.obj.proj_of_mem_of_ne hz h]
      exact T.zero_mem

/-- **The subobject that a highest vector generates** has only lower weights besides. -/
theorem exists_generated {V : FreeLusztigRep G ℂ q} {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) (hv0 : v ≠ 0)
    (hE : ∀ i (r : ℕ), r ≠ 0 → V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i r) v = 0) :
    ∃ T : Submodule ℂ V.obj.V, v ∈ T ∧ (∀ a, ∀ u ∈ T, V.obj.ρ a u ∈ T) ∧
      (∀ y, ∀ u ∈ T, V.obj.proj y u ∈ T) ∧ ∀ y, ∀ u ∈ T, u ∈ V.obj.weight y → u ≠ 0 →
        (∃ c : ℂ, u = c • v) ∨ G.twoRhoCoweight y < G.twoRhoCoweight x := by
  obtain ⟨T, hTv, hTρ, hTp, hT⟩ := exists_generated_aux hv hv0 hE
  refine ⟨T, hTv, hTρ, hTp, fun y u huT hu hu0 => or_iff_not_imp_right.2 fun hy => ?_⟩
  let N := ⨆ z, ⨆ _ : G.twoRhoCoweight z < G.twoRhoCoweight x, V.obj.weight z
  have h1 (i : I) (r : ℕ) {z} (hz : G.twoRhoCoweight z ≤ G.twoRhoCoweight x) {w}
      (hw : w ∈ V.obj.weight z) (hr : r ≠ 0) :
      V.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i r) w ∈ N := by
    refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ?_ (V.obj.F_mem i r z w hw))
    rw [map_sub, map_nsmul, nsmul_eq_mul, G.twoRhoCoweight_root]
    have := G.cartan.d_pos i
    have : (0 : ℤ) < r * (2 * G.cartan.d i) := by positivity
    omega
  have h2 : T ≤ ℂ ∙ v ⊔ N := by
    refine hT _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)) fun i r => ?_
    obtain rfl | hr := eq_or_ne r 0
    · intro u hu
      rwa [RestrictedUq.F_zero, map_one]
    · refine fun u hu => (sup_le (c := (ℂ ∙ v ⊔ N).comap (V.obj.ρ (RestrictedUq.F _ ℂ q i r))) ?_
        (iSup₂_le fun z hz w hw => Submodule.mem_sup_right (h1 i r hz.le hw hr))) hu
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup_right (h1 i r le_rfl hv hr)
  obtain ⟨w, hw, n, hn, rfl⟩ := Submodule.mem_sup.1 (h2 huT)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have h3 : V.obj.proj y n = 0 := by
    have h : N ≤ LinearMap.ker (V.obj.proj y) := iSup₂_le fun z hz w hw =>
      V.obj.proj_of_mem_of_ne hw fun h => hy (h ▸ hz)
    exact h hn
  have h4 := V.obj.proj_of_mem hu
  rw [map_add, h3, add_zero, map_smul] at h4
  obtain rfl | h := eq_or_ne x y
  · exact ⟨c, by rw [← h4, V.obj.proj_of_mem hv]⟩
  · rw [V.obj.proj_of_mem_of_ne hv h, smul_zero] at h4
    exact absurd h4.symm hu0

/-- The weights of an irreducible object lie below its highest weight. -/
theorem eq_or_lt_of_isIrreducibleRep {L : FreeLusztigRep G ℂ q} {x : Λ} {v : L.obj.V} (hv0 : v ≠ 0)
    (hv : v ∈ L.obj.weight x)
    (hE : ∀ i (r : ℕ), r ≠ 0 → L.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i r) v = 0)
    (hL : Hopf.IsIrreducibleRep (L.obj.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum ℂ q)))
    {y : Λ} (hy : L.obj.weight y ≠ ⊥) :
    y = x ∨ G.twoRhoCoweight y < G.twoRhoCoweight x := by
  obtain ⟨T, hTv, hTρ, -, hT⟩ := exists_generated hv hv0 hE
  have h : T = ⊤ := (hL.2 T fun a u hu => hTρ _ u hu).resolve_left fun h =>
    hv0 ((Submodule.mem_bot ℂ).1 (h ▸ hTv))
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hy
  refine (hT y u (h ▸ Submodule.mem_top) hu hu0).imp_left fun ⟨c, hc⟩ => ?_
  by_contra hxy
  have h1 := L.obj.proj_of_mem hu
  rw [hc, map_smul, L.obj.proj_of_mem_of_ne hv (Ne.symm hxy), smul_zero] at h1
  exact hu0 (hc.trans h1.symm)

/-- The weights of the irreducible object of a dominant highest weight. -/
private theorem exists_irreducible_lt (q : ℂˣ) {x : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) :
    ∃ (L : FreeLusztigRep G ℂ q) (v : L.obj.V), v ≠ 0 ∧ v ∈ L.obj.weight x ∧
      (∀ i (r : ℕ), r ≠ 0 → L.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i r) v = 0) ∧
      (∀ P : Submodule ℂ L.obj.V, v ∈ P → (∀ a, ∀ u ∈ P, L.obj.ρ a u ∈ P) → P = ⊤) ∧
      ∀ y, (repCharacter L).coeff y ≠ 0 → y = x ∨ G.twoRhoCoweight y < G.twoRhoCoweight x := by
  obtain ⟨L, v, hv0, hv, hE, hL⟩ := SmallHopf.exists_irreducible q hx
  exact ⟨L, v, hv0, hv, hE, fun P hvP hP => (hL.2 P fun a u hu => hP _ u hu).resolve_left fun h =>
    hv0 ((Submodule.mem_bot ℂ).1 (h ▸ hvP)), fun y hy =>
      eq_or_lt_of_isIrreducibleRep hv0 hv hE hL (coeff_repCharacter_ne_zero.1 hy)⟩

section Height

variable {f : AddMonoidAlgebra ℂ Λ} (hf : ∀ i x, f.coeff (x - G.coroot i x • G.root i) = f.coeff x)

include hf

/-- A weight of maximal height of an invariant function is dominant. -/
private theorem coroot_nonneg_of_forall_le {x : Λ} (hx : f.coeff x ≠ 0)
    (h : ∀ y, f.coeff y ≠ 0 → G.twoRhoCoweight y ≤ G.twoRhoCoweight x) (i : I) :
    0 ≤ G.coroot i x := by
  by_contra! hi
  have h1 := h _ ((hf i x).trans_ne hx)
  rw [map_sub, map_zsmul, G.twoRhoCoweight_root, smul_eq_mul] at h1
  have := G.cartan.d_pos i
  have := mul_neg_of_neg_of_pos hi (show (0 : ℤ) < 2 * G.cartan.d i by omega)
  omega

/-- An invariant function without weights of height at least `0` is zero. -/
private theorem eq_zero_of_forall_neg (h : ∀ x, f.coeff x ≠ 0 → G.twoRhoCoweight x < 0) :
    f = 0 := by
  rw [← AddMonoidAlgebra.coeff_eq_zero, ← Finsupp.support_eq_empty]
  by_contra! h0
  obtain ⟨x, hx, hmax⟩ := f.coeff.support.exists_max_image G.twoRhoCoweight h0
  rw [Finsupp.mem_support_iff] at hx
  refine (h x hx).not_ge ?_
  rw [G.twoRhoCoweight_apply]
  exact Finset.sum_nonneg fun i _ => mul_nonneg
    (zero_le_one.trans (G.isFiniteType.one_le_twoRho i)) (mul_nonneg (by positivity)
      (coroot_nonneg_of_forall_le hf hx (fun y hy => hmax y (Finsupp.mem_support_iff.2 hy)) i))

end Height

/-- There is a bound for the heights of the weights of a function. -/
private theorem exists_forall_lt (G : ReductiveDatum I Λ) (f : AddMonoidAlgebra ℂ Λ) :
    ∃ n : ℕ, ∀ x, f.coeff x ≠ 0 → G.twoRhoCoweight x < n := by
  obtain ⟨B, hB⟩ := (f.coeff.support.finite_toSet.image G.twoRhoCoweight).bddAbove
  refine ⟨B.toNat + 1, fun y hy => ?_⟩
  have := hB ⟨y, Finsupp.mem_support_iff.2 hy, rfl⟩
  omega

/-- **Invariant functions are combinations** of any invariant functions that have all the dominant
weights as their highest weights. -/
theorem mem_span_of_dominant {S : Set (AddMonoidAlgebra ℂ Λ)}
    (hS : ∀ g ∈ S, ∀ i x, g.coeff (x - G.coroot i x • G.root i) = g.coeff x)
    (hdom : ∀ x, (∀ i, 0 ≤ G.coroot i x) → ∃ g ∈ S, g.coeff x ≠ 0 ∧
      ∀ y, g.coeff y ≠ 0 → y = x ∨ G.twoRhoCoweight y < G.twoRhoCoweight x)
    {f : AddMonoidAlgebra ℂ Λ} (hf : ∀ i x, f.coeff (x - G.coroot i x • G.root i) = f.coeff x) :
    f ∈ Submodule.span ℂ S := by
  classical
  obtain ⟨n, hn⟩ := exists_forall_lt G f
  induction n generalizing f with
  | zero => exact eq_zero_of_forall_neg hf hn ▸ Submodule.zero_mem _
  | succ n ih =>
    let T := f.coeff.support.filter fun x => G.twoRhoCoweight x = n
    have hT (x) (hx : x ∈ T) (i) : 0 ≤ G.coroot i x := by
      obtain ⟨hx, hxn⟩ := Finset.mem_filter.1 hx
      refine coroot_nonneg_of_forall_le hf (Finsupp.mem_support_iff.1 hx) (fun y hy => ?_) i
      have := hn y hy
      omega
    choose c hcS hcx hc using fun x : T => hdom x (hT x x.2)
    let g := ∑ x : T, (f.coeff x / (c x).coeff x) • c x
    have hg : g ∈ Submodule.span ℂ S :=
      Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span (hcS x))
    have hgx (x) : g.coeff x = ∑ y : T, f.coeff y / (c y).coeff y * (c y).coeff x := by
      simp only [g, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [← sub_add_cancel f g]
    refine Submodule.add_mem _ (ih (fun i x => ?_) fun x hx => ?_) hg
    · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, Finsupp.sub_apply, hf, hgx, hgx]
      simp only [hS _ (hcS _)]
    · by_contra! hxn
      refine hx ?_
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hgx, sub_eq_zero]
      have h0 (y : T) (hy : x ≠ y) : (c y).coeff x = 0 := by
        by_contra h
        have := (hc y x h).resolve_left hy
        have := (Finset.mem_filter.1 y.2).2
        omega
      by_cases hxT : x ∈ T
      · rw [Finset.sum_eq_single ⟨x, hxT⟩ (fun y _ hy => ?_) fun h => absurd (Finset.mem_univ _) h,
          div_mul_cancel₀ _ (hcx ⟨x, hxT⟩)]
        rw [h0 y fun h => hy (Subtype.ext h.symm), mul_zero]
      · rw [Finset.sum_eq_zero fun y _ => by rw [h0 y fun h => hxT (h ▸ y.2), mul_zero]]
        by_contra h
        refine hxT (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, ?_⟩)
        have := hn x h
        omega

/-- **Characters span the invariant functions.** -/
theorem mem_span_repCharacter (q : ℂˣ) {f : AddMonoidAlgebra ℂ Λ}
    (hf : ∀ i x, f.coeff (x - G.coroot i x • G.root i) = f.coeff x) :
    f ∈ Submodule.span ℂ (Set.range (repCharacter (G := G) (q := q))) := by
  refine mem_span_of_dominant ?_ (fun x hx => ?_) hf
  · rintro _ ⟨V, rfl⟩ i x
    rw [coeff_repCharacter, coeff_repCharacter, finrank_weight_reflection]
  · obtain ⟨L, v, hv0, hv, -, -, hL⟩ := exists_irreducible_lt (G := G) q hx
    exact ⟨_, ⟨L, rfl⟩, coeff_repCharacter_ne_zero.2 ((Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩), hL⟩

/-- A function on the objects is additive if it is additive on short exact sequences. -/
def IsAdditive {M : Type*} [AddCommGroup M] (τ : FreeLusztigRep G ℂ q → M) : Prop :=
  ∀ ⦃U V W : FreeLusztigRep G ℂ q⦄ (f : U ⟶ V) (g : V ⟶ W), Function.Injective f.hom.1 →
    Function.Surjective g.hom.1 → Function.Exact f.hom.1 g.hom.1 → τ V = τ U + τ W

namespace IsAdditive

variable {M : Type*} [AddCommGroup M] {τ : FreeLusztigRep G ℂ q → M} (hτ : IsAdditive τ)

include hτ

private theorem eq_zero {V : FreeLusztigRep G ℂ q} (h : Subsingleton V.obj.V) : τ V = 0 := by
  have h1 := hτ (𝟙 V) (𝟙 V) Function.injective_id Function.surjective_id fun v =>
    ⟨fun _ => ⟨v, rfl⟩, fun _ => Subsingleton.elim _ _⟩
  simpa using h1

/-- The kernel, the image and the cokernel of a morphism. -/
private theorem exists_image {V W : FreeLusztigRep G ℂ q} (g : V ⟶ W) :
    ∃ K R C : FreeLusztigRep G ℂ q, τ V = τ K + τ R ∧ τ W = τ R + τ C ∧
      (∀ y, K.obj.weight y ≠ ⊥ → ∃ u ∈ V.obj.weight y, u ≠ 0 ∧ g.hom.1 u = 0) ∧
      (∀ y, C.obj.weight y ≠ ⊥ → W.obj.weight y ≠ ⊥) ∧
      Module.finrank ℂ C.obj.V + Module.finrank ℂ (LinearMap.range g.hom.1) =
        Module.finrank ℂ W.obj.V := by
  have hK (a) (v) (hv : v ∈ LinearMap.ker g.hom.1) : V.obj.ρ a v ∈ LinearMap.ker g.hom.1 :=
    (LinearMap.congr_fun (g.hom.2.1 a) v).trans ((congrArg (W.obj.ρ a) hv).trans (map_zero _))
  have hK' (x) (v) (hv : v ∈ LinearMap.ker g.hom.1) : V.obj.proj x v ∈ LinearMap.ker g.hom.1 :=
    (LinearMap.congr_fun (V.obj.comp_proj g.hom.2.2 x) v).trans
      ((congrArg (W.obj.proj x) hv).trans (map_zero _))
  have hR (a) (v) (hv : v ∈ LinearMap.range g.hom.1) : W.obj.ρ a v ∈ LinearMap.range g.hom.1 := by
    obtain ⟨u, rfl⟩ := hv
    exact ⟨V.obj.ρ a u, LinearMap.congr_fun (g.hom.2.1 a) u⟩
  have hR' (x) (v) (hv : v ∈ LinearMap.range g.hom.1) :
      W.obj.proj x v ∈ LinearMap.range g.hom.1 := by
    obtain ⟨u, rfl⟩ := hv
    exact ⟨V.obj.proj x u, LinearMap.congr_fun (V.obj.comp_proj g.hom.2.2 x) u⟩
  let K : FreeLusztigRep G ℂ q := ⟨V.obj.restrict _ hK hK',
    inferInstanceAs (Module.Finite ℂ (LinearMap.ker g.hom.1)),
    inferInstanceAs (Module.Free ℂ (LinearMap.ker g.hom.1))⟩
  let R : FreeLusztigRep G ℂ q := ⟨W.obj.restrict _ hR hR',
    inferInstanceAs (Module.Finite ℂ (LinearMap.range g.hom.1)),
    inferInstanceAs (Module.Free ℂ (LinearMap.range g.hom.1))⟩
  let C : FreeLusztigRep G ℂ q := ⟨W.obj.quotient _ hR hR',
    inferInstanceAs (Module.Finite ℂ (W.obj.V ⧸ LinearMap.range g.hom.1)),
    inferInstanceAs (Module.Free ℂ (W.obj.V ⧸ LinearMap.range g.hom.1))⟩
  let k : K ⟶ V := ObjectProperty.homMk (V.obj.restrictι _ hK hK')
  let p : V ⟶ R := ObjectProperty.homMk ⟨g.hom.1.rangeRestrict,
    fun a => LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (g.hom.2.1 a) v),
    fun x v hv => g.hom.2.2 x v hv⟩
  let r : R ⟶ W := ObjectProperty.homMk (W.obj.restrictι _ hR hR')
  let c : W ⟶ C := ObjectProperty.homMk ⟨(LinearMap.range g.hom.1).mkQ,
    fun a => LinearMap.ext fun v => rfl, fun x v hv => ⟨v, hv, rfl⟩⟩
  refine ⟨K, R, C, hτ k p Subtype.val_injective g.hom.1.surjective_rangeRestrict fun v => ?_,
    hτ r c Subtype.val_injective (Submodule.mkQ_surjective _) fun v => ?_, fun y hy => ?_,
    fun y hy h => hy ?_, (LinearMap.range g.hom.1).finrank_quotient_add_finrank⟩
  · exact ⟨fun h => ⟨⟨v, congrArg Subtype.val h⟩, rfl⟩, fun ⟨u, hu⟩ => hu ▸ Subtype.ext u.2⟩
  · exact (Submodule.Quotient.mk_eq_zero _).trans ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨u, hu⟩ => hu ▸ u.2⟩
  · obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hy
    exact ⟨u.1, hu, fun h => hu0 (Subtype.ext h), u.2⟩
  · exact (congrArg (Submodule.map (LinearMap.range g.hom.1).mkQ) h).trans (Submodule.map_bot _)

/-- An additive function that vanishes on an irreducible object of every highest weight is zero. -/
private theorem eq_zero_of_irreducible
    (h : ∀ x, (∀ i, 0 ≤ G.coroot i x) → ∃ (L : FreeLusztigRep G ℂ q) (v : L.obj.V), v ≠ 0 ∧
      v ∈ L.obj.weight x ∧
      (∀ i (r : ℕ), r ≠ 0 → L.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i r) v = 0) ∧
      (∀ P : Submodule ℂ L.obj.V, v ∈ P → (∀ a, ∀ u ∈ P, L.obj.ρ a u ∈ P) → P = ⊤) ∧ τ L = 0)
    (V : FreeLusztigRep G ℂ q) : τ V = 0 := by
  obtain ⟨n, hn⟩ := exists_forall_lt G (repCharacter V)
  simp only [coeff_repCharacter_ne_zero] at hn
  have hinv (V : FreeLusztigRep G ℂ q) (i x) : (repCharacter V).coeff
      (x - G.coroot i x • G.root i) = (repCharacter V).coeff x :=
    congrArg Nat.cast (finrank_weight_reflection V i x)
  induction n generalizing V with
  | zero =>
    have h1 := eq_zero_of_forall_neg (hinv V) fun x hx => hn x (coeff_repCharacter_ne_zero.1 hx)
    have h2 (y) : V.obj.weight y = ⊥ := not_not.1 fun hy =>
      coeff_repCharacter_ne_zero.2 hy (by rw [h1]; rfl)
    refine hτ.eq_zero (Submodule.subsingleton_iff ℂ |>.1 (subsingleton_of_bot_eq_top ?_))
    rw [← V.obj.iSup_weight, iSup_congr h2, iSup_bot]
  | succ n ih =>
    induction hd : Module.finrank ℂ V.obj.V using Nat.strong_induction_on generalizing V with
    | _ d ihd =>
    by_cases hy : ∃ y, V.obj.weight y ≠ ⊥ ∧ G.twoRhoCoweight y = n
    swap
    · exact ih V fun y hy' => lt_of_le_of_ne (Int.lt_add_one_iff.1 (by exact_mod_cast hn y hy'))
        fun h => hy ⟨y, hy', h⟩
    obtain ⟨y, hy, hyn⟩ := hy
    have hlt (z) (hz : G.twoRhoCoweight y < G.twoRhoCoweight z) : V.obj.weight z = ⊥ :=
      by_contra fun h => by
        have := hn z h
        omega
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hy
    obtain ⟨L, u, hu0, hu, huE, hL, hL0⟩ := h y (coroot_nonneg_of_forall_le (hinv V)
      (coeff_repCharacter_ne_zero.2 hy) fun z hz => not_lt.1 fun h =>
        coeff_repCharacter_ne_zero.1 hz (hlt z h))
    have hvE (i) (r : ℕ) (hr : r ≠ 0) :
        V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i r) v = 0 := by
      have h1 := V.obj.E_mem i r y v hv
      rw [hlt] at h1
      · exact (Submodule.mem_bot ℂ).1 h1
      · rw [map_add, map_nsmul, G.twoRhoCoweight_root, nsmul_eq_mul]
        have := G.cartan.d_pos i
        have : (0 : ℤ) < r * (2 * G.cartan.d i) := by positivity
        omega
    let X := SmallImage.prodFree V L
    obtain ⟨T, hT, hTρ, hTp, hTw⟩ := exists_generated (V := X) (x := y) (v := (v, u)) ⟨hv, hu⟩
      (fun h => hv0 (congrArg Prod.fst h)) fun i r hr => Prod.ext (hvE i r hr) (huE i r hr)
    have := X.property.1
    let D : FreeLusztigRep G ℂ q := ⟨X.obj.restrict T hTρ hTp,
      inferInstanceAs (Module.Finite ℂ T), inferInstanceAs (Module.Free ℂ T)⟩
    let g₁ : D ⟶ V := ObjectProperty.homMk ⟨LinearMap.fst ℂ V.obj.V L.obj.V ∘ₗ T.subtype,
      fun a => rfl, fun x w hw => hw.1⟩
    let g₂ : D ⟶ L := ObjectProperty.homMk ⟨LinearMap.snd ℂ V.obj.V L.obj.V ∘ₗ T.subtype,
      fun a => rfl, fun x w hw => hw.2⟩
    obtain ⟨K₁, R₁, C₁, h1, h2, h3, h4, h5⟩ := hτ.exists_image g₁
    obtain ⟨K₂, R₂, C₂, h1', h2', h3', h4', h5'⟩ := hτ.exists_image g₂
    have hK₁ : τ K₁ = 0 := ih _ fun z hz => by
      obtain ⟨w, hw, hw0, hw'⟩ := h3 z hz
      obtain ⟨c, hc⟩ | h := hTw z w.1 w.2 hw fun h => hw0 (Subtype.ext h)
      · have h : c • v = 0 := (congrArg Prod.fst hc).symm.trans hw'
        obtain rfl := (smul_eq_zero.1 h).resolve_right hv0
        exact absurd (Subtype.ext (hc.trans (zero_smul ℂ _))) hw0
      · omega
    have hK₂ : τ K₂ = 0 := ih _ fun z hz => by
      obtain ⟨w, hw, hw0, hw'⟩ := h3' z hz
      obtain ⟨c, hc⟩ | h := hTw z w.1 w.2 hw fun h => hw0 (Subtype.ext h)
      · have h : c • u = 0 := (congrArg Prod.snd hc).symm.trans hw'
        obtain rfl := (smul_eq_zero.1 h).resolve_right hu0
        exact absurd (Subtype.ext (hc.trans (zero_smul ℂ _))) hw0
      · omega
    have hC₂ : τ C₂ = 0 := by
      have h6 := hL (LinearMap.range g₂.hom.1) ⟨⟨_, hT⟩, rfl⟩ fun a _ ⟨w, hw⟩ =>
        ⟨D.obj.ρ a w, (LinearMap.congr_fun (g₂.hom.2.1 a) w).trans (congrArg _ hw)⟩
      rw [h6, finrank_top, add_eq_right] at h5'
      exact hτ.eq_zero (Module.finrank_zero_iff.1 h5')
    have hC₁ : τ C₁ = 0 := by
      refine ihd _ ?_ C₁ (fun z hz => hn z (h4 z hz)) rfl
      have h6 : 0 < Module.finrank ℂ (LinearMap.range g₁.hom.1) :=
        Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, ⟨⟨_, hT⟩, rfl⟩⟩, fun h =>
          hv0 (congrArg Subtype.val h)⟩
      omega
    have hR₂ : τ R₂ = 0 := by simpa [hC₂, hL0] using h2'.symm
    rw [hK₂, hR₂, add_zero, h1, hK₁, zero_add] at h1'
    rw [h2, h1', hC₁, add_zero]

/-- **Additive functions are linear functions of the character.** -/
theorem exists_linearMap [Module ℂ M] :
    ∃ T : AddMonoidAlgebra ℂ Λ →ₗ[ℂ] M, ∀ V, T (repCharacter V) = τ V := by
  classical
  choose L v hv0 hv hE hL hw using fun x : {x : Λ // ∀ i, 0 ≤ G.coroot i x} =>
    exists_irreducible_lt (G := G) q x.2
  have h1 : LinearIndependent ℂ fun x => repCharacter (L x) := by
    refine linearIndependent_iff'.2 fun s g hg x hx => by_contra fun hgx => ?_
    obtain ⟨y, hy, hmax⟩ := (s.filter (g · ≠ 0)).exists_max_image
      (fun x => G.twoRhoCoweight x.1) ⟨x, Finset.mem_filter.2 ⟨hx, hgx⟩⟩
    obtain ⟨hys, hgy⟩ := Finset.mem_filter.1 hy
    have h := congrArg (fun f : AddMonoidAlgebra ℂ Λ => f.coeff y.1) hg
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    rw [Finset.sum_eq_single y (fun z hz hzy => ?_) fun h => absurd hys h] at h
    · exact (smul_eq_zero.1 h).elim hgy (coeff_repCharacter_ne_zero.2
        ((Submodule.ne_bot_iff _).2 ⟨_, hv y, hv0 y⟩))
    · by_contra h
      obtain h2 | h2 := hw z y (right_ne_zero_of_smul h)
      · exact hzy (Subtype.ext h2.symm)
      · exact h2.not_ge (hmax z (Finset.mem_filter.2 ⟨hz, left_ne_zero_of_smul h⟩))
  obtain ⟨r, hr⟩ := (Finsupp.linearCombination ℂ fun x =>
    repCharacter (L x)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h1)
  let T := Finsupp.linearCombination ℂ (fun x => τ (L x)) ∘ₗ r
  have hT (x) : T (repCharacter (L x)) = τ (L x) := by
    have h := LinearMap.congr_fun hr (.single x 1)
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul] at h
    rw [LinearMap.comp_apply, h, LinearMap.id_apply, Finsupp.linearCombination_single, one_smul]
  have h2 : IsAdditive fun V => τ V - T (repCharacter V) := fun U V W f g hf hg h => by
    dsimp only
    rw [hτ f g hf hg h, repCharacter_eq_add f g hf hg h, map_add, add_sub_add_comm]
  refine ⟨T, fun V => (sub_eq_zero.1 (h2.eq_zero_of_irreducible (fun x hx =>
    ⟨L ⟨x, hx⟩, v ⟨x, hx⟩, hv0 _, hv _, hE _, hL _, ?_⟩) V)).symm⟩
  rw [hT, sub_self]

end IsAdditive

end StatementNotions.GenusOne

end
