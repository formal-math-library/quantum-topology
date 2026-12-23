import Canon.Lemmas.StableMappingClass.RationalLoop.HomotopyExtension
import Canon.Lemmas.StableMappingClass.RationalLoop.LinearPart
import Canon.Lemmas.StableMappingClass.RationalLoop.LinearSpace
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Rational lifting into a homotopy monoid

Let `φ` be an additive map from a Kan homotopy monoid to a simplicial rational vector space that
is, up to multiples, injective and surjective on spheres. Then a map from a finite relative
complex to the vector space lifts, up to a positive multiple and up to homotopy.

## Main definitions

* `StableMappingClass.RationalLoop.IsRationalEquiv`: the hypothesis on spheres.

## Main results

* `StableMappingClass.RationalLoop.IsRationalEquiv.exists_lift`: the lifting theorem.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

variable {X : SSet.{0}} {V : SMod} {L : SSet.{0}}

/-- An additive map to a simplicial vector space which, up to positive multiples, detects null
spheres of dimension less than `D - 1` and realises relative cycles. -/
structure IsRationalEquiv (D : ℕ) (A : HMonoid X) (φ : X ⟶ underlying V) : Prop where
  mul_comp : Homotopic (A.mul ≫ φ) (fst X X ≫ φ + snd X X ≫ φ)
  one_comp : φ.app (op ⦋0⦌) A.one = 0
  null : ∀ n < D, ∀ (b : (∂Δ[n] : SSet.{0}) ⟶ X), (∃ c, (∂Δ[n]).ι ≫ c = b ≫ φ) →
    ∃ k > 0, ∃ c, (∂Δ[n]).ι ≫ c = b ≫ A.power k
  realise : ∀ (n : ℕ) (y : Δ[n] ⟶ underlying V), (∂Δ[n]).ι ≫ y = 0 → ∃ k > 0, ∀ j : ℕ,
    ∃ e : Δ[n] ⟶ X, (∂Δ[n]).ι ≫ e = A.unit _ ∧ ∃ w : Δ[n + 1] ⟶ underlying V,
      (∀ i : Fin (n + 1), SSet.stdSimplex.δ i.succ ≫ w = 0) ∧
        SSet.stdSimplex.δ 0 ≫ w = e ≫ φ - ((j * k : ℕ) : ℚ) • y

/-- An end of a glued homotopy restricts to the end of the restriction. -/
theorem comp_ends_uncurry {P Q : SSet.{0}} (k : P ⟶ Q)
    (G : Q ⟶ (ihom Δ[1]).obj (underlying V)) :
    (k ≫ SSet.ι₀ ≫ (β_ Q Δ[1]).hom ≫ MonoidalClosed.uncurry G =
      SSet.ι₀ ≫ (β_ P Δ[1]).hom ≫ MonoidalClosed.uncurry (k ≫ G)) ∧
    (k ≫ SSet.ι₁ ≫ (β_ Q Δ[1]).hom ≫ MonoidalClosed.uncurry G =
      SSet.ι₁ ≫ (β_ P Δ[1]).hom ≫ MonoidalClosed.uncurry (k ≫ G)) := by
  constructor <;>
  · rw [MonoidalClosed.uncurry_natural_left, ← BraidedCategory.braiding_naturality_left_assoc]
    simp only [← Category.assoc]
    congr 2

namespace IsRationalEquiv

variable {D : ℕ} {A : HMonoid X} {φ : X ⟶ underlying V} (H : IsRationalEquiv D A φ)
include H

/-- Products go to sums. -/
theorem prod_comp (f g : L ⟶ X) : Homotopic (A.prod f g ≫ φ) (f ≫ φ + g ≫ φ) := by
  have h := H.mul_comp.comp_left (lift f g)
  rw [comp_add, lift_fst_assoc, lift_snd_assoc, ← Category.assoc] at h
  exact h

/-- The unit goes to zero. -/
theorem unit_comp : A.unit L ≫ φ = 0 := by
  rw [HMonoid.unit, SSet.const_comp, H.one_comp, const_zero]

/-- Multiples go to multiples. -/
theorem multiple_comp (f : L ⟶ X) : ∀ k, Homotopic (A.multiple f k ≫ φ) ((k : ℚ) • (f ≫ φ))
  | 0 => Homotopic.of_eq (by rw [Nat.cast_zero, zero_smul]; exact H.unit_comp)
  | k + 1 => by
    rw [Nat.cast_succ, add_smul, one_smul, add_comm ((k : ℚ) • (f ≫ φ))]
    exact (H.prod_comp f _).trans ((Homotopic.refl _).add (multiple_comp f k))

variable [SSet.KanComplex X]

open SSet.relativeCellComplexOfMono in
/-- Where the composite with `φ` extends over the cells of one dimension, so does a positive
multiple of the map. -/
theorem exists_power_extension {M : SSet.{0}} [M.Finite] (i : L ⟶ M) (d : ℕ) (hd : d < D)
    (g : (SSet.skeletonOfMono i d : SSet) ⟶ X)
    (h₁ : (SSet.skeletonOfMono i (d + 1) : SSet) ⟶ underlying V) (hr₁ : r i d ≫ h₁ = g ≫ φ) :
    ∃ K : ℕ, 0 < K ∧ ∃ g₁ : (SSet.skeletonOfMono i (d + 1) : SSet) ⟶ X,
      r i d ≫ g₁ = g ≫ A.power K := by
  classical
  have : Finite (Cell i d) := Finite.of_injective
    (fun c => (⟨c.simplex, c.nonDegenerate⟩ : M.nonDegenerate d)) fun a b e => by
      ext
      exact congrArg Subtype.val e
  have := Fintype.ofFinite (Cell i d)
  have hcell : ∀ c : Cell i d, (∂Δ[d]).ι ≫ c.ιSigmaStdSimplex ≫ b i d =
      c.ιSigmaBoundary ≫ t i d ≫ r i d := fun c => by
    rw [w i d, ← Category.assoc (f := c.ιSigmaBoundary), c.ι_l, Category.assoc]
  choose kc hkc cc hcc using fun c : Cell i d => H.null d hd (c.ιSigmaBoundary ≫ t i d ≫ g)
    ⟨c.ιSigmaStdSimplex ≫ b i d ≫ h₁, by
      rw [reassoc_of% (hcell c), hr₁, Category.assoc, Category.assoc]⟩
  let K := ∏ c, kc c
  have hK : 0 < K := Finset.prod_pos fun c _ => hkc c
  have hext : ∀ c : Cell i d, ∃ e : Δ[d] ⟶ X,
      (∂Δ[d]).ι ≫ e = c.ιSigmaBoundary ≫ t i d ≫ g ≫ A.power K := by
    intro c
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem kc (Finset.mem_univ c)
    obtain ⟨e, he, -⟩ := exists_extension_homotopic (∂Δ[d]).ι (cc c ≫ A.power m)
      (a := c.ιSigmaBoundary ≫ t i d ≫ g ≫ A.power K) (by
        rw [reassoc_of% (hcc c), show K = m * kc c from hm.trans (mul_comm _ _)]
        refine ((?_ : Homotopic (A.power (kc c) ≫ A.power m) (A.power (m * kc c))).comp_left g
          |>.comp_left (t i d) |>.comp_left c.ιSigmaBoundary)
        rw [A.comp_power]
        exact (A.multiple_mul _ _ _).symm)
    exact ⟨e, he⟩
  choose ec hec using hext
  let g₁ : (SSet.skeletonOfMono i (d + 1) : SSet) ⟶ X :=
    (isPushout i d).desc (g ≫ A.power K) (Sigma.desc ec) (by
      refine Sigma.hom_ext _ _ fun c => ?_
      rw [← Category.assoc, ← Category.assoc (f := c.ιSigmaBoundary) (g := l i d), c.ι_l,
        Category.assoc, Category.assoc, Sigma.ι_desc, hec c])
  have hg₁ : r i d ≫ g₁ = g ≫ A.power K := (isPushout i d).inl_desc _ _ _
  exact ⟨K, hK, g₁, hg₁⟩

omit [SSet.KanComplex X] in
open SSet.relativeCellComplexOfMono in
/-- A map to the vector space that vanishes on the lower skeleton is, up to a positive multiple
and homotopy, the composite of a map that is the unit there. -/
theorem exists_realisation {M : SSet.{0}} [M.Finite] (i : L ⟶ M) (d : ℕ)
    (z : (SSet.skeletonOfMono i (d + 1) : SSet) ⟶ underlying V) (hz : r i d ≫ z = 0) :
    ∃ K₂ : ℕ, 0 < K₂ ∧ ∃ q : (SSet.skeletonOfMono i (d + 1) : SSet) ⟶ X,
      r i d ≫ q = A.unit _ ∧ Homotopic (q ≫ φ) ((K₂ : ℚ) • z) := by
  classical
  have : Finite (Cell i d) := Finite.of_injective
    (fun c => (⟨c.simplex, c.nonDegenerate⟩ : M.nonDegenerate d)) fun a b e => by
      ext
      exact congrArg Subtype.val e
  have := Fintype.ofFinite (Cell i d)
  have hcell : ∀ c : Cell i d, (∂Δ[d]).ι ≫ c.ιSigmaStdSimplex ≫ b i d =
      c.ιSigmaBoundary ≫ t i d ≫ r i d := fun c => by
    rw [w i d, ← Category.assoc (f := c.ιSigmaBoundary), c.ι_l, Category.assoc]
  choose lc hlc hlc' using fun c : Cell i d => H.realise d (c.ιSigmaStdSimplex ≫ b i d ≫ z) (by
    rw [reassoc_of% (hcell c), hz, comp_zero', comp_zero'])
  let K₂ := ∏ c, lc c
  have hK₂ : 0 < K₂ := Finset.prod_pos fun c _ => hlc c
  have hreal : ∀ c : Cell i d, ∃ e : Δ[d] ⟶ X, (∂Δ[d]).ι ≫ e = A.unit _ ∧
      ∃ H' : Δ[d] ⊗ Δ[1] ⟶ underlying V, SSet.ι₀ ≫ H' = 0 ∧
        SSet.ι₁ ≫ H' = e ≫ φ - (K₂ : ℚ) • (c.ιSigmaStdSimplex ≫ b i d ≫ z) ∧
          (∂Δ[d]).ι ▷ Δ[1] ≫ H' = 0 := by
    intro c
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem lc (Finset.mem_univ c)
    obtain ⟨e, he, v, hv, hv'⟩ := hlc' c m
    obtain ⟨H', a₀, a₁, a₂⟩ := exists_cone_homotopy v hv
    refine ⟨e, he, H', a₀, ?_, a₂⟩
    rw [a₁, hv', show K₂ = m * lc c from hm.trans (mul_comm _ _)]
  choose qc hqc Hc hc₀ hc₁ hc₂ using hreal
  let q : (SSet.skeletonOfMono i (d + 1) : SSet) ⟶ X :=
    (isPushout i d).desc (A.unit _) (Sigma.desc qc) (by
      refine Sigma.hom_ext _ _ fun c => ?_
      rw [← Category.assoc (f := c.ιSigmaBoundary) (g := l i d), c.ι_l, Category.assoc,
        Sigma.ι_desc, hqc c, ← Category.assoc, A.comp_unit])
  let G : (SSet.skeletonOfMono i (d + 1) : SSet) ⟶ (ihom Δ[1]).obj (underlying V) :=
    (isPushout i d).desc (MonoidalClosed.curry 0)
      (Sigma.desc fun c => MonoidalClosed.curry ((β_ Δ[1] Δ[d]).hom ≫ Hc c)) (by
        refine Sigma.hom_ext _ _ fun c => ?_
        rw [← Category.assoc (f := c.ιSigmaBoundary) (g := l i d), c.ι_l,
          Category.assoc (f := (∂Δ[d]).ι), Sigma.ι_desc, ← Category.assoc (f := c.ιSigmaBoundary),
          ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
          BraidedCategory.braiding_naturality_right_assoc,
          hc₂ c]
        rfl)
  have hq : Homotopic (q ≫ φ) ((K₂ : ℚ) • z) := by
    have e : SSet.ι₀ ≫ (β_ _ Δ[1]).hom ≫ MonoidalClosed.uncurry G = 0 ∧
        SSet.ι₁ ≫ (β_ _ Δ[1]).hom ≫ MonoidalClosed.uncurry G = q ≫ φ - (K₂ : ℚ) • z := by
      constructor <;>
        refine (isPushout i d).hom_ext ?_ (Sigma.hom_ext _ _ fun c => ?_)
      · rw [(comp_ends_uncurry _ G).1, IsPushout.inl_desc, MonoidalClosed.uncurry_curry]
        rfl
      · rw [← Category.assoc, (comp_ends_uncurry _ G).1, Category.assoc,
          IsPushout.inr_desc, Sigma.ι_desc, MonoidalClosed.uncurry_curry,
          SymmetricCategory.symmetry_assoc, hc₀ c]
        rfl
      · rw [(comp_ends_uncurry _ G).2, IsPushout.inl_desc, MonoidalClosed.uncurry_curry, comp_sub,
          comp_smul, hz, smul_zero, sub_zero, IsPushout.inl_desc_assoc, H.unit_comp]
        rfl
      · rw [← Category.assoc, (comp_ends_uncurry _ G).2, Category.assoc,
          IsPushout.inr_desc, Sigma.ι_desc, MonoidalClosed.uncurry_curry,
          SymmetricCategory.symmetry_assoc, hc₁ c, comp_sub (b i d) (q ≫ φ),
          comp_smul, comp_sub _ (b i d ≫ q ≫ φ), comp_smul,
          IsPushout.inr_desc_assoc, Sigma.ι_desc_assoc, Sigma.ι_desc_assoc]
    have h0 : Homotopic (0 : (SSet.skeletonOfMono i (d + 1) : SSet) ⟶ underlying V)
        (q ≫ φ - (K₂ : ℚ) • z) := Homotopic.of_map _ e.1 e.2
    simpa using h0.symm.add (Homotopic.refl ((K₂ : ℚ) • z))
  exact ⟨K₂, hK₂, q, (isPushout i d).inl_desc _ _ _, hq⟩

open SSet.relativeCellComplexOfMono in
/-- Lifting over the cells of one dimension. -/
theorem exists_lift_step {M : SSet.{0}} [M.Finite] (i : L ⟶ M) (d : ℕ) (hd : d < D)
    (h : M ⟶ underlying V) (g : (SSet.skeletonOfMono i d : SSet) ⟶ X) (k : ℕ)
    (hg : Homotopic (g ≫ φ) ((k : ℚ) • ((SSet.skeletonOfMono i d).ι ≫ h))) :
    ∃ j > 0, ∃ g' : (SSet.skeletonOfMono i (d + 1) : SSet) ⟶ X,
      Homotopic (r i d ≫ g') (A.multiple g j) ∧
        Homotopic (g' ≫ φ) (((j * k : ℕ) : ℚ) • ((SSet.skeletonOfMono i (d + 1)).ι ≫ h)) := by
  obtain ⟨h₁, hr₁, hh₁⟩ := exists_extension_homotopic (r i d)
    ((k : ℚ) • ((SSet.skeletonOfMono i (d + 1)).ι ≫ h)) (a := g ≫ φ) (by
      rw [comp_smul, ← Category.assoc, SSet.Subcomplex.homOfLE_ι]
      exact hg.symm)
  obtain ⟨K, hK, g₁, hg₁⟩ := H.exists_power_extension i d hd g h₁ hr₁
  obtain ⟨h₂, hr₂, hh₂⟩ := exists_extension_homotopic (r i d) ((K : ℚ) • h₁)
    (a := r i d ≫ g₁ ≫ φ) (by
      rw [comp_smul, hr₁, reassoc_of% hg₁, ← Category.assoc, A.comp_power]
      exact (H.multiple_comp g K).symm)
  let z := h₂ - g₁ ≫ φ
  have hz : r i d ≫ z = 0 := by rw [comp_sub, hr₂, sub_self]
  obtain ⟨K₂, hK₂, q, hq₀, hq⟩ := H.exists_realisation i d z hz
  refine ⟨K₂ * K, Nat.mul_pos hK₂ hK, A.prod (A.multiple g₁ K₂) q, ?_, ?_⟩
  · rw [A.comp_prod, A.comp_multiple, hg₁, hq₀, A.comp_power]
    exact (A.prod_unit _).trans (A.multiple_mul g K K₂).symm
  · refine (H.prod_comp _ _).trans (((H.multiple_comp g₁ K₂).add hq).trans ?_)
    rw [← smul_add, add_sub_cancel]
    refine (hh₂.symm.smul _).trans ?_
    rw [smul_smul]
    refine (hh₁.symm.smul _).trans (Homotopic.of_eq ?_)
    rw [smul_smul]
    push_cast
    rfl

/-- A map from a finite complex to the vector space lifts, relative to a subcomplex, up to a
positive multiple and up to homotopy. -/
theorem exists_lift {M : SSet.{0}} [M.Finite] [M.HasDimensionLT D] (i : L ⟶ M) [Mono i]
    (a : L ⟶ X)
    (h : M ⟶ underlying V) (ha : Homotopic (a ≫ φ) (i ≫ h)) :
    ∃ k > 0, ∃ g : M ⟶ X, Homotopic (i ≫ g) (A.multiple a k) ∧
      Homotopic (g ≫ φ) ((k : ℚ) • h) := by
  have hle : ∀ d, SSet.Subcomplex.range i ≤ SSet.skeletonOfMono i d := fun d => le_sup_left
  have main : ∀ d ≤ D, ∃ k > 0, ∃ g : (SSet.skeletonOfMono i d : SSet) ⟶ X,
      Homotopic (SSet.Subcomplex.lift i (hle d) ≫ g) (A.multiple a k) ∧
        Homotopic (g ≫ φ) ((k : ℚ) • ((SSet.skeletonOfMono i d).ι ≫ h)) := by
    intro d hd
    induction d with
    | zero =>
      let j : (SSet.skeletonOfMono i 0 : SSet) ⟶ L :=
        SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i).le ≫
          inv (SSet.Subcomplex.toRange i)
      have hj : SSet.Subcomplex.lift i (hle 0) ≫ j = 𝟙 L := by
        rw [← Category.assoc, IsIso.comp_inv_eq, Category.id_comp,
          ← cancel_mono (SSet.Subcomplex.range i).ι]
        simp
      have hj' : j ≫ i = (SSet.skeletonOfMono i 0).ι := by
        rw [Category.assoc, show inv (SSet.Subcomplex.toRange i) ≫ i =
          (SSet.Subcomplex.range i).ι by simp [IsIso.inv_comp_eq]]
        simp
      refine ⟨1, one_pos, j ≫ a, ?_, ?_⟩
      · rw [reassoc_of% hj]
        exact (A.prod_unit a).symm
      · rw [Nat.cast_one, one_smul, Category.assoc, ← reassoc_of% hj']
        exact ha.comp_left j
    | succ d ih =>
      obtain ⟨k, hk, g, hg, hg'⟩ := ih (Nat.le_of_succ_le hd)
      obtain ⟨j, hj, g', hr, hg''⟩ := H.exists_lift_step i d hd h g k hg'
      refine ⟨j * k, Nat.mul_pos hj hk, g', ?_, hg''⟩
      rw [show SSet.Subcomplex.lift i (hle (d + 1)) = SSet.Subcomplex.lift i (hle d) ≫
        SSet.relativeCellComplexOfMono.r i d by
          rw [← cancel_mono (SSet.Subcomplex.ι _)]; simp, Category.assoc]
      refine (hr.comp_left _).trans ?_
      rw [A.comp_multiple]
      exact (A.multiple_congr hg j).trans (A.multiple_mul a k j).symm
  obtain ⟨k, hk, g, hg, hg'⟩ := main D le_rfl
  have htop : SSet.skeletonOfMono i D = ⊤ := by
    rw [SSet.Subcomplex.eq_top_iff_contains_nonDegenerate]
    intro n x hx
    rw [SSet.skeletonOfMono_obj_eq_top i (M.dim_lt_of_nonDegenerate ⟨x, hx⟩ D)]
    trivial
  let u : M ⟶ (SSet.skeletonOfMono i D : SSet) :=
    SSet.Subcomplex.lift (𝟙 M) (by simp [htop])
  refine ⟨k, hk, u ≫ g, ?_, ?_⟩
  · rw [← Category.assoc, show i ≫ u = SSet.Subcomplex.lift i (hle D) by
      rw [← cancel_mono (SSet.Subcomplex.ι _)]; simp [u]]
    exact hg
  · have h1 := hg'.comp_left u
    rw [comp_smul, show u ≫ (SSet.skeletonOfMono i D).ι ≫ h = h by simp [u],
      ← Category.assoc] at h1
    exact h1

open SSet.KanHomotopy in
/-- Maps from a finite complex whose composites with `φ` are homotopic have homotopic positive
multiples. -/
theorem exists_multiple_homotopic [L.Finite] {l : ℕ} [L.HasDimensionLT l] (hl : l + 1 ≤ D)
    (f f' : L ⟶ X)
    (hf : Homotopic (f ≫ φ) (f' ≫ φ)) :
    ∃ k > 0, Homotopic (A.multiple f k) (A.multiple f' k) := by
  obtain ⟨F⟩ := hf.nonempty
  let P : SSet.{0} := L ⊗ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{0} Bool)
  let e : Bool → (L ⟶ P) := fun b =>
    { app := fun n => ↾fun x => ((x, ⟨b⟩) : L.obj n × ULift.{0} Bool) }
  let p : P ⟶ X :=
    { app := fun n => ↾fun x => cond x.2.down (f'.app n x.1) (f.app n x.1)
      naturality := fun n m θ => by
        ext ⟨x, ⟨_ | _⟩⟩
        · exact NatTrans.naturality_apply f θ x
        · exact NatTrans.naturality_apply f' θ x }
  let i : P ⟶ L ⊗ Δ[1] := L ◁ endpoints
  have : Mono i := by
    have h : ∀ n, Mono (i.app n) := fun n => by
      rw [mono_iff_injective]
      rintro ⟨x, s⟩ ⟨x', s'⟩ h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext h₁ ((mono_iff_injective (endpoints.app n)).1 inferInstance h₂)
    exact NatTrans.mono_of_mono_app _
  have h₀ : e false ≫ i = SSet.ι₀ := by
    ext n x
    · rfl
    · apply SSet.stdSimplex.objEquiv.injective
      ext j : 3
      rfl
  have h₁ : e true ≫ i = SSet.ι₁ := by
    ext n x
    · rfl
    · apply SSet.stdSimplex.objEquiv.injective
      ext j : 3
      rfl
  have := SSet.hasDimensionLT_prod L Δ[1] l 2 D
  obtain ⟨k, hk, g, hg, -⟩ := H.exists_lift i p F.h (Homotopic.of_eq (by
    ext n ⟨x, ⟨_ | _⟩⟩
    · exact congrArg (fun u => u.app n x)
        (show e false ≫ p ≫ φ = e false ≫ i ≫ F.h by rw [reassoc_of% h₀, F.h₀]; rfl)
    · exact congrArg (fun u => u.app n x)
        (show e true ≫ p ≫ φ = e true ≫ i ≫ F.h by rw [reassoc_of% h₁, F.h₁]; rfl)))
  refine ⟨k, hk, ?_⟩
  have g₀ := hg.comp_left (e false)
  have g₁ := hg.comp_left (e true)
  rw [A.comp_multiple, show e false ≫ p = f from rfl, reassoc_of% h₀] at g₀
  rw [A.comp_multiple, show e true ≫ p = f' from rfl, reassoc_of% h₁] at g₁
  exact g₀.symm.trans ((Homotopic.of_map g rfl rfl).trans g₁)

end IsRationalEquiv

end StableMappingClass.RationalLoop
