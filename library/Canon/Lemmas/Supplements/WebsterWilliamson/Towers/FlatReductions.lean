import Canon.Lemmas.Supplements.WebsterWilliamson.DerivedUnits
import Canon.Lemmas.Supplements.WebsterWilliamson.Reductions
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.FlatLevels
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Generated

/-!
# Reductions of complexes of flat modules

Let `G` be the restriction of scalars from modules over the ring modulo `c ^ n` to modules over the
ring modulo `c ^ (n + 1)`, in an abelian category, and let `L` be its left adjoint, which takes a
module to its quotient by `c ^ n`. Then the map from a bounded complex `P` of flat modules to `L P`
is universal among the maps from `P` to complexes of modules over the ring modulo `c ^ n`, and the
cohomology of `L P` lies in every class of modules that contains the cohomology of `P` and is closed
under exact sequences.

## Main definition

* `Supplements.Towers.IsReduction adj c n`: the left adjoint consists of the quotients by `c ^ n`.

## Main results

* `Supplements.Towers.bijective_derivedUnit_comp_map_of_hasRoots`: the universal property.
* `Supplements.Towers.prop_homologyFunctor_reduction`: the cohomology.
-/

open CategoryTheory Limits DerivedCategory Pretriangulated WebsterWilliamson
open FurtherNotions.WebsterWilliamson

noncomputable section

namespace Supplements.Towers

section

variable {A : Type*} [Category* A] [Abelian A] {c : ℕ}

/-- Let `P` be a flat module over the ring modulo `c ^ (n + 1)`, and let `X` be its quotient by
`c ^ n`. Then `P` is an extension of a module `Y` by `X`, and an extension of `X` by `Y`, such that
the composite of the maps between `P` and `Y` is the multiplication by `c ^ n`. -/
theorem exists_shortExact_of_hasRoots {n : ℕ} {P X : A} (h₀ : c ^ (n + 1) • 𝟙 P = 0)
    (hP : HasRoots c 1 n P) (p : P ⟶ X) [Epi p] {w : (c ^ n • 𝟙 P) ≫ p = 0}
    (hp : (ShortComplex.mk _ _ w).Exact) :
    ∃ (Y : A) (s : X ⟶ P) (b : P ⟶ Y) (a : Y ⟶ P) (w₁ : s ≫ b = 0) (w₂ : a ≫ p = 0),
      (ShortComplex.mk s b w₁).ShortExact ∧ (ShortComplex.mk a p w₂).ShortExact ∧
        b ≫ a = c ^ n • 𝟙 P := by
  obtain ⟨u₁, h₁⟩ := (hasRoots_iff_exact (by rwa [add_comm])).1 hP
  obtain ⟨u₂, h₂⟩ := (hasRoots_iff_exact h₀).1 (hasRoots_of_add_eq hP rfl)
  let b := kernel.lift p (c ^ n • 𝟙 P) w
  have : Epi b := hp.epi_kernelLift
  let s : X ⟶ P := hp.desc (c ^ 1 • 𝟙 P) u₁
  have hs : p ≫ s = c ^ 1 • 𝟙 P := hp.g_desc _ u₁
  have hb : b ≫ kernel.ι p = c ^ n • 𝟙 P := kernel.lift_ι _ _ _
  have w₁ : s ≫ b = 0 := by
    rw [← cancel_epi p, ← cancel_mono (kernel.ι p), Category.assoc, Category.assoc, hb,
      reassoc_of% hs, u₂, comp_zero, zero_comp]
  refine ⟨_, s, b, kernel.ι p, w₁, kernel.condition p, ?_,
    { exact := ShortComplex.exact_kernel p }, hb⟩
  have : Mono s := by
    refine Preadditive.mono_of_cancel_zero _ fun {T} x hx ↦ ?_
    obtain ⟨T₁, q₁, _, y, hy⟩ := surjective_up_to_refinements_of_epi p x
    obtain ⟨T₂, q₂, _, (z : T₂ ⟶ P), hz⟩ := h₁.exact_up_to_refinements y (by
      change y ≫ (c ^ 1 • 𝟙 P) = 0
      rw [← hs, ← reassoc_of% hy, hx, comp_zero])
    rw [← cancel_epi q₁, ← cancel_epi q₂, hy, reassoc_of% hz]
    simp [w]
  let φ : ShortComplex.mk (c ^ 1 • 𝟙 P) b (by
      rw [← cancel_mono (kernel.ι p), Category.assoc, hb, u₂, zero_comp]) ⟶ .mk _ _ u₂ :=
    ⟨𝟙 _, 𝟙 _, kernel.ι p, by simp, by simp [hb]⟩
  let ψ : ShortComplex.mk (c ^ 1 • 𝟙 P) b (by
      rw [← cancel_mono (kernel.ι p), Category.assoc, hb, u₂, zero_comp]) ⟶ .mk _ _ w₁ :=
    ⟨p, 𝟙 _, 𝟙 _, by simp [hs], by simp⟩
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι p))
  have : Epi ψ.τ₁ := ‹Epi p›
  have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono ψ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  have h := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 h₂)
  exact { exact := h }

end

section

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {P : ObjectProperty A}
  [IsClosedUnderExact P] [P.ContainsZero]

omit [P.ContainsZero] in
theorem prop_obj₃ {T : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _) {i j : ℤ}
    (h : i + 1 = j) (h₁ : P ((homologyFunctor A i).obj T.obj₁))
    (h₂ : P ((homologyFunctor A i).obj T.obj₂)) (h₁' : P ((homologyFunctor A j).obj T.obj₁))
    (h₂' : P ((homologyFunctor A j).obj T.obj₂)) : P ((homologyFunctor A i).obj T.obj₃) :=
  IsClosedUnderExact.prop_of_exact (HomologySequence.exact₂ _ hT i)
    (HomologySequence.exact₃ _ hT i j h) (HomologySequence.exact₁ _ hT i j h) h₁ h₂ h₁' h₂'

/-- Let `K` be an extension of `Y` by `X`, and an extension of `X` by `Y`. If the cohomology of `K`
lies in a class that is closed under exact sequences, and `X` is bounded above, then the cohomology
of `X` lies in that class. -/
theorem prop_of_two_triangles {K X Y : DerivedCategory A} {s : X ⟶ K} {b : K ⟶ Y} {a : Y ⟶ K}
    {p : K ⟶ X} {d d'} (h₁ : Triangle.mk s b d ∈ distTriang _)
    (h₂ : Triangle.mk a p d' ∈ distTriang _) (hK : ∀ i, P ((homologyFunctor A i).obj K)) {n : ℤ}
    (hX : X.IsLE n) (i : ℤ) : P ((homologyFunctor A i).obj X) := by
  obtain ⟨C, v, w, h₃⟩ := distinguished_cocone_triangle (b ≫ a)
  let O := Triangulated.someOctahedron rfl (rot_of_distTriang _ h₁) h₂ h₃
  have hC (i : ℤ) : P ((homologyFunctor A i).obj C) := prop_obj₃ h₃ rfl (hK _) (hK _) (hK _) (hK _)
  suffices ∀ (k : ℕ) (i : ℤ), n < i + k → P ((homologyFunctor A i).obj X) from
    this (n - i + 1).toNat i (by lia)
  intro k
  induction k with
  | zero => exact fun i hi ↦ P.prop_of_isZero (isZero_of_isLE X n i (by simpa using hi))
  | succ k ih =>
    intro i hi
    have e (j j' : ℤ) (h : 1 + j = j') := ((homologyFunctor A 0).shiftIso 1 j j' h).app X
    exact prop_obj₃ O.mem rfl (P.prop_of_iso (e i (i + 1) (add_comm _ _)).symm (ih _ (by lia)))
      (hC _) (P.prop_of_iso (e (i + 1) (i + 2) (by lia)).symm (ih _ (by lia))) (hC _)

end

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] {L : A ⥤ B} {G : B ⥤ A} {c n : ℕ}

/-- The left adjoint `L` takes the objects of `A`, which are modules over the ring modulo
`c ^ (n + 1)`, to their quotients by `c ^ n`. -/
structure IsReduction (adj : L ⊣ G) (c n : ℕ) : Prop where
  smul_eq_zero (V : A) : c ^ (n + 1) • 𝟙 V = 0
  epi (V : A) : Epi (adj.unit.app V)
  exact (V : A) : ∃ w, (ShortComplex.mk (c ^ n • 𝟙 V) (adj.unit.app V) w).Exact

variable {adj : L ⊣ G} (h : IsReduction adj c n)

include h

/-- An extension of a flat module by an injective module over the quotient ring splits. -/
theorem exists_retraction_of_hasRoots [G.Full] [G.Faithful] {T : ShortComplex A} (hT : T.ShortExact)
    (h₃ : HasRoots c 1 n T.X₃) {J : B} [Injective J] (e : T.X₁ ≅ G.obj J) :
    ∃ r : T.X₂ ⟶ T.X₁, T.f ≫ r = 𝟙 _ := by
  obtain ⟨u, hu⟩ := G.map_surjective (e.inv ≫ T.f ≫ adj.unit.app T.X₂)
  have h₁ : c ^ n • 𝟙 T.X₁ = 0 := by
    have hJ : c ^ n • 𝟙 (G.obj J) = 0 := (cancel_mono (adj.unit.app (G.obj J))).1
      ((h.exact (G.obj J)).choose.trans zero_comp.symm)
    rw [← e.hom_inv_id, ← Preadditive.comp_nsmul, ← Category.id_comp e.inv,
      ← Preadditive.nsmul_comp, hJ, zero_comp, comp_zero]
  have : Mono (G.map u) := Preadditive.mono_of_cancel_zero _ fun {X} x hx ↦ by
    obtain ⟨Y, q, _, (y : Y ⟶ T.X₂), hy⟩ := (h.exact T.X₂).choose_spec.exact_up_to_refinements
      (x ≫ e.inv ≫ T.f) (by simpa [hu] using hx)
    have h₀ : q ≫ x ≫ e.inv = 0 := eq_zero_of_comp_eq_smul hT (hasRoots_of_add_eq h₃ rfl) h₁
      (h.smul_eq_zero _) (y := y) (by simpa using hy)
    exact (cancel_epi q).1 ((cancel_mono e.inv).1 (by simpa using h₀))
  have := G.mono_of_mono_map this
  refine ⟨adj.unit.app T.X₂ ≫ G.map (Injective.factorThru (𝟙 J) u) ≫ e.inv, ?_⟩
  rw [← cancel_epi e.inv, ← reassoc_of% hu, ← G.map_comp_assoc, Injective.comp_factorThru, G.map_id,
    Category.id_comp, Category.comp_id]

section Linear

variable {D R : Type*} [Category* D] [Abelian D] [CommRing R] [Linear R D] (Φ : A ⥤ D) [Φ.Additive]
  [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]

/-- The reduction of a module is flat, if the module is. -/
theorem killsMultiples_map {x y : R} (hxy : x * y = c ^ n) {V : A}
    (hV : KillsMultiples x (y * c) (Φ.obj V)) : KillsMultiples x y (Φ.obj (G.obj (L.obj V))) := by
  have := h.epi V
  obtain ⟨w, h'⟩ := h.exact V
  refine killsMultiples_of_exact (p := Φ.map (adj.unit.app V)) (w := ?_) hxy ?_ hV
  · rw [natCast_pow_smul_id, ← Φ.map_id, ← Functor.map_nsmul, ← Φ.map_comp]
    exact (congrArg Φ.map w).trans (Φ.map_zero _ _)
  · simpa [ShortComplex.map, natCast_pow_smul_id, Functor.map_nsmul] using h'.map Φ

omit h in
theorem hasRoots_of_killsMultiples [Φ.Faithful] {i j : ℕ} {V : A} (h₀ : c ^ (i + j) • 𝟙 V = 0)
    (h : KillsMultiples (c ^ i : R) (c ^ j) (Φ.obj V)) : HasRoots c i j V := by
  obtain ⟨w, h⟩ := (killsMultiples_iff_exact (by
    rw [← pow_add, natCast_pow_smul_id, ← Φ.map_id, ← Functor.map_nsmul, h₀, Φ.map_zero])).1 h
  refine (hasRoots_iff_exact h₀).2 ⟨?_, (ShortComplex.exact_map_iff_of_faithful _ Φ).1 ?_⟩
  · rw [Preadditive.comp_nsmul, Category.comp_id, smul_smul, ← pow_add, h₀]
  · simpa [ShortComplex.map, natCast_pow_smul_id, Functor.map_nsmul] using h

end Linear

variable [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] [L.Additive] [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The cohomology of the quotient by `c ^ n` of a bounded complex of flat modules. -/
theorem prop_homologyFunctor_reduction {P : ObjectProperty A} [IsClosedUnderExact P]
    [P.ContainsZero] {K : CochainComplex A ℤ} {m : ℤ} (hm : K.IsStrictlyLE m)
    (hK : ∀ i, HasRoots c 1 n (K.X i)) (hP : ∀ i, P ((homologyFunctor A i).obj (Q.obj K))) (i : ℤ) :
    P (G.obj ((homologyFunctor B i).obj (Q.obj ((L.mapHomologicalComplex _).obj K)))) := by
  have h₀ : c ^ (n + 1) • 𝟙 K = 0 := HomologicalComplex.hom_ext _ _ fun i ↦ h.smul_eq_zero (K.X i)
  have hK' (i : ℤ) := (hasRoots_iff_exact (by
    rw [add_comm]
    exact h.smul_eq_zero _)).1 (hK i)
  let p := adj.mapComplexes.unit.app K
  have : Epi p := @HomologicalComplex.epi_of_epi_f _ _ _ _ _ _ _ p fun i ↦ h.epi (K.X i)
  obtain ⟨Y, s, b, a, w₁, w₂, h₁, h₂, -⟩ := exists_shortExact_of_hasRoots h₀
    ((hasRoots_iff_exact (by rwa [add_comm])).2
      ⟨HomologicalComplex.hom_ext _ _ fun i ↦ (hK' i).choose,
        HomologicalComplex.exact_of_degreewise_exact _ fun i ↦ (hK' i).choose_spec⟩) p
          (w := HomologicalComplex.hom_ext _ _ fun i ↦ (h.exact (K.X i)).choose)
            (HomologicalComplex.exact_of_degreewise_exact _ fun i ↦ (h.exact (K.X i)).choose_spec)
  let e : (homologyFunctor A i).obj (Q.obj ((G.mapHomologicalComplex _).obj
      ((L.mapHomologicalComplex _).obj K))) ≅ G.obj ((homologyFunctor B i).obj (Q.obj _)) :=
    (homologyFunctor A i).mapIso (G.mapDerivedCategoryFactors.symm.app _) ≪≫
      (G.mapDerivedHomologyIso i).app _
  exact P.prop_of_iso e (prop_of_two_triangles (n := m) (triangleOfSES_distinguished h₁)
    (triangleOfSES_distinguished h₂) hP (by dsimp; infer_instance) i)

variable [G.Full] [G.Faithful] [EnoughInjectives A] [EnoughInjectives B]

/-- The map from a bounded complex `P` of flat modules to its quotient by `c ^ n` is universal among
the maps from `P` to complexes of modules over the ring modulo `c ^ n`. -/
theorem bijective_derivedUnit_comp_map_of_hasRoots
    (hA : ∀ X, ∃ (V : A) (p : V ⟶ X), Epi p ∧ HasRoots c 1 n V) {P : CochainComplex A ℤ} {a b : ℤ}
    (ha : P.IsStrictlyGE a) (hb : P.IsStrictlyLE b) (hP : ∀ i, HasRoots c 1 n (P.X i))
    {K : DerivedCategory B} (hK : TStructure.t.plus K) : Function.Bijective
      fun f : Q.obj ((L.mapHomologicalComplex _).obj P) ⟶ K ↦
        derivedUnit adj P ≫ G.mapDerivedCategory.map f :=
  have := hasExt_of_hasDerivedCategory A
  bijective_derivedUnit_comp_map (Φ := HasRoots c 1 n) hA adj
    (fun _ _ ↦ extAcyclic_of_splits hA (fun hS h₂ h₃ ↦ hasRoots_kernel hS h₂
      (hasRoots_of_add_eq h₃ rfl) (h.smul_eq_zero _)) fun hS h₃ e ↦
        exists_retraction_of_hasRoots h hS h₃ e) ha hb hP hK

end Supplements.Towers
