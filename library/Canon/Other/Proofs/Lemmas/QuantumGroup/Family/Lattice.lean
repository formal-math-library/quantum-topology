import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Braided
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Specialise
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module

/-!
# Lattices of highest weight representations

Over a principal ideal domain `S` inside its field of fractions `K`, the monomials in the `F i`
applied to a singular vector that generates a weight representation over `K` span a weight
representation over `S` with weight spaces of the same ranks, generated in the same way.

## Main results

* `Canon.WeightRepresentation.exists_lattice`
-/

noncomputable section

open scoped TensorProduct

namespace Canon.WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] {q : Sˣ}

variable (K : Type u) [Field K] [Algebra S K] [IsFractionRing S K]

/-- A weight representation over `K` generated under the `F i` by a singular vector of weight `l`
has a lattice over `S` generated in the same way, with weight spaces of the same ranks. -/
theorem exists_lattice (hD : D.IsFiniteType) (L : WeightRepresentation R (baseParameter K q))
    {l : X} {v : L.space} (hv : v ∈ L.weightSpace l) (hE : ∀ i, L.E i v = 0)
    (hgen : Submodule.span K (Set.range fun a => L.monomialF a v) = ⊤) :
    ∃ (M : WeightRepresentation R q) (u : M.space), u ∈ M.weightSpace l ∧ (∀ i, M.E i u = 0) ∧
      Submodule.span S (Set.range fun a => M.monomialF a u) = ⊤ ∧
      ∀ μ, Module.finrank S (M.weightSpace μ) = Module.finrank K (L.weightSpace μ) := by
  classical
  let _ : Module S L.space := Module.compHom L.space (algebraMap S K)
  have : IsScalarTower S K L.space := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.IsTorsionFree S L.space := Module.IsTorsionFree.trans_faithfulSMul S K L.space
  set M : Submodule S L.space := Submodule.span S (Set.range fun a => L.monomialF a v) with hM
  have hmem : ∀ a, L.monomialF a v ∈ M := fun a => Submodule.subset_span ⟨a, rfl⟩
  have hF : ∀ i, ∀ x ∈ M, L.F i x ∈ M := fun i x hx => (Submodule.span_le.2 (by
    rintro _ ⟨a, rfl⟩
    exact hmem (i :: a)) : M ≤ M.comap ((L.F i).restrictScalars S)) hx
  have hq : ∀ (i : I) (n : ℤ), qInt (baseParameter K q ^ D.d i) n =
      algebraMap S K (qInt (q ^ D.d i) n) := fun i n => by rw [map_qInt, map_pow]
  have hEword : ∀ (a : List I) i, L.E i (L.monomialF a v) ∈ M := by
    intro a
    induction a with
    | nil => intro i; simp [monomialF, hE]
    | cons j a ih =>
      intro i
      rw [monomialF_cons, Module.End.mul_apply]
      rcases eq_or_ne i j with rfl | h
      · rw [← sub_add_cancel (L.E i (L.F i _)) (L.F i (L.E i (L.monomialF a v))),
          L.E_F_self i _ _ (L.monomialF_mem a hv), hq, algebraMap_smul]
        exact add_mem (M.smul_mem _ (hmem a)) (hF _ _ (ih i))
      · rw [← Module.End.mul_apply, L.E_F_ne i j h, Module.End.mul_apply]
        exact hF _ _ (ih i)
  have hEM : ∀ i, ∀ x ∈ M, L.E i x ∈ M := fun i x hx => (Submodule.span_le.2 (by
    rintro _ ⟨a, rfl⟩
    exact hEword a i) : M ≤ M.comap ((L.E i).restrictScalars S)) hx
  have hproj : ∀ μ, ∀ x ∈ M, L.weightProj μ x ∈ M := fun μ x hx => (Submodule.span_le.2 (by
    rintro _ ⟨a, rfl⟩
    change L.weightProj μ (L.monomialF a v) ∈ M
    rcases eq_or_ne (l - (a.map R.root).sum) μ with h | h
    · rw [L.weightProj_self (h ▸ L.monomialF_mem a hv)]; exact hmem a
    · rw [L.weightProj_ne h (L.monomialF_mem a hv)]; exact zero_mem _) :
    M ≤ M.comap ((L.weightProj μ).restrictScalars S)) hx
  have : Module.Finite S M := by
    obtain ⟨s, hs⟩ := L.exchanged.exists_monomialE_support (HighestVector.rootHom_injective hD)
    refine Module.Finite.iff_fg.2 ⟨s.image fun a => L.monomialF a v,
      le_antisymm ?_ (Submodule.span_le.2 ?_)⟩
    · rw [Finset.coe_image]
      exact Submodule.span_mono (Set.image_subset_range _ _)
    · rintro _ ⟨a, rfl⟩
      by_cases ha : a ∈ s
      · exact Submodule.subset_span (Finset.mem_image_of_mem _ ha)
      · rw [show (fun a => L.monomialF a v) a = 0 from LinearMap.congr_fun (hs a ha) v]
        exact zero_mem _
  have : Module.Free S M := Module.free_of_finite_type_torsion_free'
  let P : X → Submodule S M := fun μ => ((L.weightSpace μ).restrictScalars S).comap M.subtype
  have hsemi : ∀ (g : Module.End S M) (f : Module.End K L.space), (∀ x, (g x : L.space) = f x) →
      ∀ (n : ℕ) x, ((g ^ n) x : L.space) = (f ^ n) x := fun g f h n => by
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]
  have hserre : ∀ (g : I → Module.End S M) (f : I → Module.End K L.space),
      (∀ i x, (g i x : L.space) = f i x) → ∀ i j (x : M),
      (D.quantumSerre q g i j x : L.space) = D.quantumSerre (baseParameter K q) f i j x := by
    intro g f h i j x
    simp only [CartanDatum.quantumSerre, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.End.mul_apply, Submodule.coe_sum, Submodule.coe_smul, hsemi _ _ (h i), h j]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← algebraMap_smul K, map_mul, map_pow, map_neg, map_one, map_qBinom, map_pow]
  let E : I → Module.End S M := fun i => ((L.E i).restrictScalars S).restrict (hEM i)
  let F : I → Module.End S M := fun i => ((L.F i).restrictScalars S).restrict (hF i)
  let W : WeightRepresentation R q :=
    { space := M
      weightSpace := P
      weightSpace_indep := iSupIndep_def.2 fun μ => Submodule.disjoint_def.2 fun x hx hx' => by
        have h₀ : L.weightProj μ (x : L.space) = 0 :=
          (iSup₂_le fun ν hν (y : M) (hy : y ∈ P ν) => LinearMap.mem_ker.2 (L.weightProj_ne hν hy) :
            ⨆ (ν) (_ : ν ≠ μ), P ν ≤
              LinearMap.ker ((L.weightProj μ).restrictScalars S ∘ₗ M.subtype)) hx'
        exact Subtype.ext ((L.weightProj_self hx).symm.trans h₀)
      iSup_weightSpace := eq_top_iff.2 fun x _ => by
        have hM' : M ≤ (⨆ μ, P μ).map M.subtype := Submodule.span_le.2 (by
          rintro _ ⟨a, rfl⟩
          exact ⟨⟨_, hmem a⟩, Submodule.mem_iSup_of_mem _ (L.monomialF_mem a hv), rfl⟩)
        obtain ⟨y, hy, e⟩ := hM' x.2
        rwa [Subtype.ext e] at hy
      E := E
      F := F
      E_mem := fun i μ x hx => L.E_mem i μ x hx
      F_mem := fun i μ x hx => L.F_mem i μ x hx
      E_F_self := fun i μ x hx => Subtype.ext <| (L.E_F_self i μ x hx).trans <| by
        rw [hq, algebraMap_smul, Submodule.coe_smul]
      E_F_ne := fun i j h => LinearMap.ext fun x => Subtype.ext
        (LinearMap.congr_fun (L.E_F_ne i j h) (x : L.space))
      serre_E := fun i j h => LinearMap.ext fun x => Subtype.ext <|
        (hserre E L.E (fun _ _ => rfl) i j x).trans (LinearMap.congr_fun (L.serre_E i j h) x.1)
      serre_F := fun i j h => LinearMap.ext fun x => Subtype.ext <|
        (hserre F L.F (fun _ _ => rfl) i j x).trans (LinearMap.congr_fun (L.serre_F i j h) x.1) }
  have hWF : ∀ (a : List I) (x : M), (W.monomialF a x : L.space) = L.monomialF a x := fun a => by
    induction a with
    | nil => intro x; rfl
    | cons i a ih =>
      intro x
      rw [monomialF_cons, monomialF_cons, Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  refine ⟨W, ⟨v, hmem []⟩, hv, fun i => Subtype.ext (hE i), eq_top_iff.2 fun x _ => ?_,
    fun μ => ?_⟩
  · have hM' : M ≤ (Submodule.span S
        (Set.range fun a => W.monomialF a ⟨v, hmem []⟩)).map M.subtype := Submodule.span_le.2 (by
      rintro _ ⟨a, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨a, rfl⟩, hWF a _⟩)
    obtain ⟨y, hy, e⟩ := hM' x.2
    rwa [Subtype.ext e] at hy
  · have : Module.Free S (W.weightSpace μ) := Module.free_of_finite_type_torsion_free'
    let b := Module.Free.chooseBasis S (W.weightSpace μ)
    let φ : W.weightSpace μ →ₗ[S] L.weightSpace μ :=
      { toFun := fun x => ⟨(x.1 : M).1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun c x => Subtype.ext (algebraMap_smul K c _).symm }
    have hli : LinearIndependent K (φ ∘ b) :=
      (LinearIndependent.iff_fractionRing S K).1
        (b.linearIndependent.map' φ (LinearMap.ker_eq_bot.2 fun x y h =>
          Subtype.ext (Subtype.ext (congrArg Subtype.val h :))))
    have hspan : ⊤ ≤ Submodule.span K (Set.range (φ ∘ b)) := by
      intro x _
      have hx : (x : L.space) ∈
          Submodule.span K (Set.range fun a => L.monomialF a v) := hgen ▸ Submodule.mem_top
      have h₁ : ∀ y ∈ M, ∀ hy : L.weightProj μ y ∈ L.weightSpace μ,
          (⟨L.weightProj μ y, hy⟩ : L.weightSpace μ) ∈ Submodule.span K (Set.range (φ ∘ b)) :=
        fun y hy hy' => by
          let z : W.weightSpace μ := ⟨⟨_, hproj μ y hy⟩, hy'⟩
          have hz : φ z ∈ (Submodule.span S (Set.range b)).map φ :=
            ⟨z, b.span_eq.symm ▸ Submodule.mem_top, rfl⟩
          rw [Submodule.map_span, ← Set.range_comp] at hz
          exact Submodule.span_le_restrictScalars S K _ hz
      have h₂ : Submodule.span K (Set.range fun a => L.monomialF a v) ≤
          (Submodule.span K (Set.range (φ ∘ b))).comap
            ((L.weightProj μ).codRestrict _ (L.weightProj_mem μ)) := Submodule.span_le.2 (by
        rintro _ ⟨a, rfl⟩
        exact h₁ _ (hmem a) _)
      have := h₂ hx
      rwa [Submodule.mem_comap,
        show (L.weightProj μ).codRestrict _ (L.weightProj_mem μ) (x : L.space)
        = x from Subtype.ext (L.weightProj_self x.2)] at this
    rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis (Module.Basis.mk hli hspan)]

end Canon.WeightRepresentation

end
