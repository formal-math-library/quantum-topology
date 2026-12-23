import Canon.Lemmas.QuantumAffine.CategoryO.CoproductPhi
import Canon.Lemmas.QuantumAffine.CategoryO.Weights
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# ℓ-weight spaces in category O

The weight space of a module of category `O` is the sum of the joint generalised eigenspaces of
the `φ⁺_{i,m}`, and their dimensions are additive in short exact sequences.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.iSupIndep_lWeightPart`: the ℓ-weight spaces are independent.
* `QuantumGroup.QuantumAffine.CategoryO.finrank_lWeightPart_add`: additivity.
-/

open Module

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

/-- Smaller members of an independent family with the same supremum are equal to them. -/
theorem eq_of_le_of_iSup_eq {α ι : Type*} [CompleteLattice α] [IsModularLattice α] {a b : ι → α}
    (hle : ∀ i, a i ≤ b i) (hb : iSupIndep b) (h : ⨆ i, b i ≤ ⨆ i, a i) (i : ι) : a i = b i := by
  refine le_antisymm (hle i) (le_of_eq ?_)
  calc b i = b i ⊓ (a i ⊔ ⨆ j, ⨆ _ : j ≠ i, a j) := by
        rw [← iSup_split_single a i, inf_eq_left.2 ((le_iSup b i).trans h)]
    _ = a i ⊔ b i ⊓ (⨆ j, ⨆ _ : j ≠ i, a j) := by
        rw [inf_comm, sup_inf_assoc_of_le _ (hle i), inf_comm]
    _ = a i := by
        rw [((hb i).mono_right (iSup₂_mono fun j _ => hle j)).eq_bot, sup_bot_eq]

/-- An intertwiner maps generalised eigenspaces into generalised eigenspaces. -/
theorem map_mem_maxGenEigenspace {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {g : V →ₗ[ℂ] W} {f : End ℂ V} {f' : End ℂ W} (h : ∀ v, g (f v) = f' (g v))
    {c : ℂ} {v : V} (hv : v ∈ f.maxGenEigenspace c) : g v ∈ f'.maxGenEigenspace c := by
  rw [End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨p, hp⟩ := hv
  refine ⟨p, ?_⟩
  have key : ∀ (p : ℕ) (v : V), g (((f - c • 1) ^ p) v) = ((f' - c • 1) ^ p) (g v) := by
    intro p
    induction p with
    | zero => intro v; rfl
    | succ p ih => intro v; rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ih]; simp [h]
  rw [← key, hp, map_zero]

/-- An injective intertwiner reflects generalised eigenspaces. -/
theorem mem_maxGenEigenspace_of_map_mem {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {g : V →ₗ[ℂ] W} (hg : Function.Injective g) {f : End ℂ V}
    {f' : End ℂ W} (h : ∀ v, g (f v) = f' (g v)) {c : ℂ} {v : V}
    (hv : g v ∈ f'.maxGenEigenspace c) : v ∈ f.maxGenEigenspace c := by
  rw [End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨p, hp⟩ := hv
  refine ⟨p, hg ?_⟩
  have key : ∀ (p : ℕ) (v : V), g (((f - c • 1) ^ p) v) = ((f' - c • 1) ^ p) (g v) := by
    intro p
    induction p with
    | zero => intro v; rfl
    | succ p ih => intro v; rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ih]; simp [h]
  rw [key, hp, map_zero]

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hB : BorelModes C q)

/-- The Cartan currents commute. -/
theorem phiPos_commute (i j : I) (m n : ℕ) : Commute (phiPos hB i m) (phiPos hB j n) :=
  Subtype.ext (map_phi_comm (π := toLoop C q) (toLoop_cHalf_one C q) 1 1 i j m n).eq

section Defs

variable (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- The joint generalised eigenspace of the Cartan currents inside a weight space. -/
noncomputable def lWeightPart (Φ : I → PowerSeries ℂ) : Submodule ℂ V :=
  (⨅ i, End.eigenspace (Algebra.lsmul ℂ ℂ V (Borel.k C q 1 i))
    (PowerSeries.constantCoeff (Φ i))) ⊓
    ⨅ p : I × ℕ, (Algebra.lsmul ℂ ℂ V (phiPos hB p.1 p.2)).maxGenEigenspace
      (PowerSeries.coeff p.2 (Φ p.1))

end Defs

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [Module (borel C q) U]
  [IsScalarTower ℂ (borel C q) U] [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] [AddCommGroup W] [Module ℂ W] [Module (borel C q) W]
  [IsScalarTower ℂ (borel C q) W]

/-- Membership of an ℓ-weight space. -/
theorem mem_lWeightPart {Φ : I → PowerSeries ℂ} {v : V} :
    v ∈ lWeightPart hB V Φ ↔
      (∀ i, Borel.k C q 1 i • v = PowerSeries.constantCoeff (Φ i) • v) ∧
        ∀ i m, v ∈ (Algebra.lsmul ℂ ℂ V (phiPos hB i m)).maxGenEigenspace
          (PowerSeries.coeff m (Φ i)) := by
  simp [lWeightPart, Submodule.mem_iInf, Prod.forall]

/-- It lies in the weight space of the constant terms. -/
theorem lWeightPart_le_weightSpace {Φ : I → PowerSeries ℂ} {ω : I → ℂˣ}
    (hω : ∀ i, (ω i : ℂ) = PowerSeries.constantCoeff (Φ i)) :
    lWeightPart hB V Φ ≤ Borel.weightSpace C q V ω := fun v hv => by
  rw [mem_weightSpace]
  intro i
  rw [hω i]
  exact ((mem_lWeightPart hB).1 hv).1 i

/-- The ℓ-weight spaces are independent. -/
theorem iSupIndep_lWeightPart : iSupIndep (lWeightPart hB V) := by
  have hind := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun p : I × ℕ => Algebra.lsmul ℂ ℂ V (phiPos hB p.1 p.2))
    fun a b φ => End.mapsTo_maxGenEigenspace_of_comm
      ((phiPos_commute hB b.1 a.1 b.2 a.2).map _) φ
  refine (hind.comp (f := fun Φ : I → PowerSeries ℂ => fun p : I × ℕ =>
    PowerSeries.coeff p.2 (Φ p.1)) fun Φ Φ' h => ?_).mono fun Φ => inf_le_right
  exact funext fun i => PowerSeries.ext fun m => congrFun h (i, m)

variable {hB} in
/-- Borel linear maps respect the ℓ-weight spaces. -/
theorem map_mem_lWeightPart (g : V →ₗ[borel C q] W) {Φ : I → PowerSeries ℂ} {v : V}
    (hv : v ∈ lWeightPart hB V Φ) : g v ∈ lWeightPart hB W Φ := by
  rw [mem_lWeightPart] at hv ⊢
  refine ⟨fun i => ?_, fun i m => ?_⟩
  · rw [← map_smul, hv.1 i, LinearMap.map_smul_of_tower]
  · exact map_mem_maxGenEigenspace (g := g.restrictScalars ℂ) (fun v => map_smul g _ v) (hv.2 i m)

/-- **A weight space is the sum of its ℓ-weight spaces.** -/
theorem weightSpace_le_iSup_lWeightPart (ω : I → ℂˣ)
    [Module.Finite ℂ (Borel.weightSpace C q V ω)] :
    Borel.weightSpace C q V ω ≤ ⨆ Φ : {Φ : I → PowerSeries ℂ //
      ∀ i, PowerSeries.constantCoeff (Φ i) = (ω i : ℂ)}, lWeightPart hB V Φ.1 := by
  set P := Borel.weightSpace C q V ω
  set f : I × ℕ → End ℂ V := fun p => Algebra.lsmul ℂ ℂ V (phiPos hB p.1 p.2)
  have hfp : ∀ p, Set.MapsTo (f p) P P := fun p v hv => by
    have h := smul_mem_weightSpace (phiPos_mem_weightPart hB p.1 p.2) hv
    rwa [show rootShift C q (0 : I → ℤ) = 1 from funext fun i => by
      simp [rootShift, C.toWeight_zero], mul_one] at h
  have hcomm : ∀ a b, Commute ((f a).restrict (hfp a)) ((f b).restrict (hfp b)) := fun a b =>
    LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun
      ((phiPos_commute hB a.1 b.1 a.2 b.2).map (Algebra.lsmul ℂ ℂ V)).eq (v : V))
  have htop := End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo
    (fun p => (f p).restrict (hfp p))
    (fun a b φ => End.mapsTo_maxGenEigenspace_of_comm (hcomm b a) φ)
    (fun p => End.iSup_maxGenEigenspace_eq_top _)
  have hle := congrArg (Submodule.map P.subtype) htop
  rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_iSup] at hle
  rw [← hle]
  refine iSup_le fun χ => ?_
  rw [← P.inf_iInf_maxGenEigenspace_of_forall_mapsTo f hfp]
  by_cases hχ : ∀ i, χ (i, 0) = (ω i : ℂ)
  · refine le_iSup_of_le ⟨fun i => PowerSeries.mk fun m => χ (i, m),
      fun i => by simpa [← PowerSeries.coeff_zero_eq_constantCoeff_apply] using hχ i⟩ fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
    rw [Submodule.mem_iInf] at hv2
    refine (mem_lWeightPart hB).2 ⟨fun i => ?_, fun i m => ?_⟩
    · rw [mem_weightSpace.1 hv1 i]
      simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hχ i]
    · simpa using hv2 (i, m)
  · push Not at hχ
    obtain ⟨i, hi⟩ := hχ
    intro v hv
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
    rw [Submodule.mem_iInf] at hv2
    have hv3 : v ∈ End.eigenspace (f (i, 0)) (ω i : ℂ) := by
      rw [End.mem_eigenspace_iff]
      show phiPos hB i 0 • v = (ω i : ℂ) • v
      rw [phiPos_zero]
      exact mem_weightSpace.1 hv1 i
    rw [Submodule.disjoint_def.1 (End.disjoint_genEigenspace (f (i, 0)) hi ⊤ ⊤) v (hv2 (i, 0))
      (End.eigenspace_le_maxGenEigenspace hv3)]
    exact zero_mem _

/-- The weight spaces of a quotient are the images of the weight spaces. -/
theorem map_weightSpace_eq (hV : (⨆ ω, Borel.weightSpace C q V ω) = ⊤) (g : V →ₗ[borel C q] W)
    (hg : Function.Surjective g) (ω : I → ℂˣ) :
    (Borel.weightSpace C q V ω).map (g.restrictScalars ℂ) = Borel.weightSpace C q W ω := by
  refine eq_of_le_of_iSup_eq (a := fun ω => (Borel.weightSpace C q V ω).map (g.restrictScalars ℂ))
    (fun ω => ?_) iSupIndep_weightSpace ?_ ω
  · rintro _ ⟨v, hv, rfl⟩
    rw [mem_weightSpace]
    intro i
    show Borel.k C q 1 i • g v = (ω i : ℂ) • g v
    rw [← map_smul, mem_weightSpace.1 hv i, LinearMap.map_smul_of_tower]
  · rw [← Submodule.map_iSup, hV, Submodule.map_top]
    refine le_trans le_top (le_of_eq ?_)
    exact (LinearMap.range_eq_top (f := g.restrictScalars ℂ) |>.2 hg).symm

/-- **Category `O` is closed under quotients.** -/
theorem isCategoryO_of_surjective (hV : Borel.IsCategoryO C q V) (g : V →ₗ[borel C q] W)
    (hg : Function.Surjective g) : Borel.IsCategoryO C q W := by
  obtain ⟨htop, hfin, S, hS⟩ := hV
  refine ⟨top_le_iff.1 ?_, fun ω => ?_, S, fun ω hω => hS ω fun h => hω ?_⟩
  · calc (⊤ : Submodule ℂ W) = (⊤ : Submodule ℂ V).map (g.restrictScalars ℂ) := by
          rw [Submodule.map_top]
          exact (LinearMap.range_eq_top (f := g.restrictScalars ℂ) |>.2 hg).symm
      _ ≤ _ := by
          rw [← htop, Submodule.map_iSup]
          exact iSup_mono fun ω => (map_weightSpace_eq htop g hg ω).le
  · rw [← map_weightSpace_eq htop g hg ω]
    have := hfin ω
    exact Module.Finite.map _ _
  · rw [← map_weightSpace_eq htop g hg ω, h, Submodule.map_bot]

/-- The weight spaces of a submodule are those of the module inside it. -/
theorem mem_weightSpace_iff_map (f : U →ₗ[borel C q] V) (hf : Function.Injective f) {ω : I → ℂˣ}
    {u : U} : u ∈ Borel.weightSpace C q U ω ↔ f u ∈ Borel.weightSpace C q V ω := by
  simp only [mem_weightSpace, ← map_smul, ← LinearMap.map_smul_of_tower, hf.eq_iff]

/-- **Category `O` is closed under submodules.** -/
theorem isCategoryO_of_injective (hV : Borel.IsCategoryO C q V) (f : U →ₗ[borel C q] V)
    (hf : Function.Injective f) : Borel.IsCategoryO C q U := by
  classical
  obtain ⟨htop, hfin, S, hS⟩ := hV
  refine ⟨eq_top_iff.2 fun u _ => ?_, fun ω => ?_, S, fun ω hω => hS ω fun h => hω ?_⟩
  · obtain ⟨w, hw, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ (f u)).1
      (htop.symm ▸ Submodule.mem_top : f u ∈ ⨆ ω, Borel.weightSpace C q V ω)
    have hmem : ∀ ω ∈ w.support, w ω ∈ LinearMap.range f := fun ω hω =>
      mem_of_sum_mem (fun χ _ => hw χ) (show w.sum (fun _ x => x) ∈ LinearMap.range f from
        hsum.symm ▸ ⟨u, rfl⟩) hω
    choose! x hx using fun ω (h : ω ∈ w.support) => LinearMap.mem_range.1 (hmem ω h)
    have hu : u = ∑ ω ∈ w.support, x ω := hf <| by
      rw [map_sum, Finset.sum_congr rfl hx]
      exact hsum.symm
    rw [hu]
    exact Submodule.sum_mem _ fun ω hω => Submodule.mem_iSup_of_mem ω
      ((mem_weightSpace_iff_map f hf).2 (by rw [hx ω hω]; exact hw ω))
  · have := hfin ω
    refine Module.Finite.of_injective ((f.restrictScalars ℂ).restrict
      (p := Borel.weightSpace C q U ω) (q := Borel.weightSpace C q V ω)
      fun u hu => (mem_weightSpace_iff_map f hf).1 hu) fun a b hab => ?_
    exact Subtype.ext (hf (congrArg Subtype.val hab))
  · exact eq_bot_iff.2 fun u hu => (Submodule.mem_bot ℂ).2 (hf (by
      rw [map_zero]; exact (Submodule.mem_bot ℂ).1 (h ▸ (mem_weightSpace_iff_map f hf).1 hu)))

variable {hB} in
/-- **The ℓ-weight spaces of a quotient are the images.** -/
theorem map_lWeightPart_eq (hV : Borel.IsCategoryO C q V) (g : V →ₗ[borel C q] W)
    (hg : Function.Surjective g) {Φ : I → PowerSeries ℂ}
    (hΦ : ∀ i, PowerSeries.constantCoeff (Φ i) ≠ 0) :
    (lWeightPart hB V Φ).map (g.restrictScalars ℂ) = lWeightPart hB W Φ := by
  set ω : I → ℂˣ := fun i => Units.mk0 _ (hΦ i)
  have := hV.2.1 ω
  refine eq_of_le_of_iSup_eq
    (a := fun Φ : {Φ : I → PowerSeries ℂ // ∀ i, PowerSeries.constantCoeff (Φ i) = (ω i : ℂ)} =>
      (lWeightPart hB V Φ.1).map (g.restrictScalars ℂ))
    (b := fun Φ => lWeightPart hB W Φ.1) (fun Φ => ?_)
    ((iSupIndep_lWeightPart hB).comp Subtype.val_injective) ?_ ⟨Φ, fun i => rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact map_mem_lWeightPart g hv
  · refine (iSup_le fun Φ => lWeightPart_le_weightSpace hB fun i => (Φ.2 i).symm).trans ?_
    rw [← map_weightSpace_eq hV.1 g hg ω, ← Submodule.map_iSup]
    exact Submodule.map_mono (weightSpace_le_iSup_lWeightPart hB ω)

/-- The ℓ-weight spaces of category `O` have finite dimension. -/
theorem finite_lWeightPart (hV : Borel.IsCategoryO C q V) {Φ : I → PowerSeries ℂ}
    (hΦ : ∀ i, PowerSeries.constantCoeff (Φ i) ≠ 0) : Module.Finite ℂ (lWeightPart hB V Φ) :=
  have := hV.2.1 fun i => Units.mk0 _ (hΦ i)
  Module.Finite.of_injective
    (Submodule.inclusion (lWeightPart_le_weightSpace hB (ω := fun i => Units.mk0 _ (hΦ i))
      fun _ => rfl))
    (Submodule.inclusion_injective _)

/-- **Additivity of the dimensions of the ℓ-weight spaces.** -/
theorem finrank_lWeightPart_add (hV : Borel.IsCategoryO C q V) (f : U →ₗ[borel C q] V)
    (g : V →ₗ[borel C q] W) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) {Φ : I → PowerSeries ℂ}
    (hΦ : ∀ i, PowerSeries.constantCoeff (Φ i) ≠ 0) :
    finrank ℂ (lWeightPart hB V Φ) =
      finrank ℂ (lWeightPart hB U Φ) + finrank ℂ (lWeightPart hB W Φ) := by
  set P := lWeightPart hB V Φ
  have := finite_lWeightPart hB hV hΦ
  set g' : P →ₗ[ℂ] W := (g.restrictScalars ℂ) ∘ₗ P.subtype
  have hrange : LinearMap.range g' = lWeightPart hB W Φ := by
    rw [LinearMap.range_comp, Submodule.range_subtype, map_lWeightPart_eq hV g hg hΦ]
  have hU : ∀ u, u ∈ lWeightPart hB U Φ ↔ f u ∈ P := fun u => by
    refine ⟨map_mem_lWeightPart f, fun h => ?_⟩
    rw [mem_lWeightPart] at h ⊢
    refine ⟨fun i => hf ?_, fun i m => ?_⟩
    · rw [map_smul, LinearMap.map_smul_of_tower, h.1 i]
    · exact mem_maxGenEigenspace_of_map_mem (g := f.restrictScalars ℂ) hf
        (fun u => map_smul f _ u) (h.2 i m)
  set e : lWeightPart hB U Φ →ₗ[ℂ] P :=
    (f.restrictScalars ℂ).restrict fun u hu => (hU u).1 hu
  have he : LinearMap.range e = LinearMap.ker g' := by
    ext ⟨v, hv⟩
    constructor
    · rintro ⟨⟨u, hu⟩, h⟩
      rw [← h]
      exact (hfg ▸ LinearMap.mem_range_self f u : f u ∈ LinearMap.ker g)
    · intro h
      obtain ⟨u, hu⟩ := (hfg.symm ▸ (show v ∈ LinearMap.ker g from h) : v ∈ LinearMap.range f)
      exact ⟨⟨u, (hU u).2 (hu.symm ▸ hv)⟩, Subtype.ext hu⟩
  have hinj : Function.Injective e := fun a b h => Subtype.ext (hf (congrArg Subtype.val h))
  have h1 := LinearMap.finrank_range_add_finrank_ker g'
  rw [hrange, ← he, LinearMap.finrank_range_of_inj hinj] at h1
  omega

end QuantumGroup.QuantumAffine.CategoryO
