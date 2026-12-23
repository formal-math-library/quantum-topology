/-
The hat complex of all generators of a diagram, as the sum of those of the single structures.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.PartCounts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.HomotopySums

/-!
# The complex of all generators

The hat complex of all generators of a diagram is the sum of the complexes of the single `Spin^c`
structures, as no disc joins generators with different structures.  So morphisms to it are
determined by their parts.

## Main definitions

* `RefinedNotions.totalComplex`, `RefinedNotions.inclusion`, `RefinedNotions.projection`: the complex of all
  generators and its summands.

## Main results

* `RefinedNotions.isEquivariantChainMap_of_part`: complexes that are a part of another one.
* `RefinedNotions.exists_sum_projection`: the identity is the sum of the parts.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality

noncomputable section

namespace RefinedNotions

section Part

variable {G G' : Type*} {L : Set ℤ} {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2}
  {ν : G → G'}

/-- **Some of the generators**: when no counts lead from them to the others nor back, their complex
is a part of that of all generators, and splits off. -/
theorem isEquivariantChainMap_of_part (hν : Injective ν) (hc : ∀ x y i, c' (ν x) (ν y) i = c x y i)
    (h0 : ∀ x, ∀ z ∉ range ν, ∀ i, c' (ν x) z i = 0 ∧ c' z (ν x) i = 0) :
    IsEquivariantChainMap (lowerLevel (ZMod 2) G L) (levelDifferential c L)
        (lowerLevel (ZMod 2) G' L) (levelDifferential c' L) (chainsOn (ZMod 2) L ν) ∧
      IsEquivariantChainMap (lowerLevel (ZMod 2) G' L) (levelDifferential c' L)
        (lowerLevel (ZMod 2) G L) (levelDifferential c L) (partOn (ZMod 2) L hν) :=
  ⟨⟨(lowerLevel_comp_chainsOn _).symm,
      (levelMap_comp_chainsOn_of_injective hν hc fun x z hz i => (h0 x z hz i).1).symm⟩,
    partOn_comp_lowerLevel hν, levelMap_comp_partOn hν hν hc (fun x z hz i => (h0 x z hz i).1)
      fun z hz x i => (h0 x z hz i).2⟩

/-- Chains are the sums of their parts when each generator belongs to exactly one of some sets. -/
theorem sum_chainsOn_comp_partOn {R G' τ : Type*} [CommRing R] {L : Set ℤ} {G : τ → Type*}
    {ν : ∀ t, G t → G'} (hν : ∀ t, Injective (ν t)) {T : Finset τ}
    (h : ∀ x, ∃ t ∈ T, x ∈ range (ν t)) (h' : ∀ t u x, ν t x ∈ range (ν u) → u = t) :
    ∑ t ∈ T, chainsOn R L (ν t) ∘ₗ partOn R L (hν t) = LinearMap.id := by
  classical
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => ?_
  obtain ⟨t, ht, x, rfl⟩ := h x
  have e : Finsupp.single (ν t x, i) r = chainsOn R L (ν t) (Finsupp.single (x, i) r) := by simp
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem t ht fun u _ hu => ?_]
  · rw [e, LinearMap.comp_apply]
    exact congrArg _ (LinearMap.congr_fun (partOn_comp_chainsOn (hν t)) _)
  · have h0 : partOn R L (hν u) (Finsupp.single (ν t x, i) r) = 0 := Finsupp.ext fun q =>
      Finsupp.single_eq_of_ne fun h => hu (h' t u x ⟨q.1, congrArg Prod.fst h⟩)
    rw [LinearMap.comp_apply, h0, map_zero]

variable {R G₀ G G' : Type*} [CommRing R] {L : Set ℤ} {ι : G₀ → G'} {ν : G → G'} (hν : Injective ν)

/-- The part of chains on a part of the part. -/
theorem partOn_comp_chainsOn_of_forall {κ : G₀ → G} (h : ∀ x, ν (κ x) = ι x) :
    partOn R L hν ∘ₗ chainsOn R L ι = chainsOn R L κ := by
  obtain rfl : ν ∘ κ = ι := funext h
  have e : chainsOn R L (ν ∘ κ) = chainsOn R L ν ∘ₗ chainsOn R L κ :=
    Finsupp.lmapDomain_comp R R (Prod.map κ id) (Prod.map ν id)
  rw [e, ← LinearMap.comp_assoc, partOn_comp_chainsOn, LinearMap.id_comp]

/-- The part of a part. -/
theorem partOn_comp_chainsOn_comp_partOn (hι : Injective ι) (h : range ι ⊆ range ν) :
    partOn R L hι ∘ₗ (chainsOn R L ν ∘ₗ partOn R L hν) = partOn R L hι := by
  refine LinearMap.ext fun v => Finsupp.ext fun ⟨x, i⟩ => ?_
  obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
  have e : Prod.map ι id (x, i) = Prod.map ν id (y, i) := Prod.ext hy.symm rfl
  refine (congrArg (chainsOn R L ν (partOn R L hν v)) e).trans ((Finsupp.mapDomain_apply
    (hν.prodMap injective_id) _ _).trans (congrArg v e.symm))

/-- The sums of a map in the hat flavour are finite. -/
theorem isSummable_hat (c : G → G' → ℤ → R) : FlavourLevels.IsSummable c Flavour.hat.levels :=
  fun _ _ _ _ => (finite_singleton 0).subset fun _ hk => hk.1

/-- The part of a map that is given by counts, in the hat flavour. -/
theorem partOn_comp_levelMap [Finite G'] {A B : Type*} {κ : A → B} {c' : A → G' → ℤ → R}
    {c : B → G → ℤ → R} (h : ∀ x v i, c' x (ν v) i = c (κ x) v i) :
    partOn R Flavour.hat.levels hν ∘ₗ levelMap c' Flavour.hat.levels =
      levelMap c Flavour.hat.levels ∘ₗ chainsOn R Flavour.hat.levels κ := by
  have : Finite G := Finite.of_injective ν hν
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => Finsupp.ext fun ⟨y, j⟩ => ?_
  have e : chainsOn R Flavour.hat.levels κ (Finsupp.single (x, i) r) = Finsupp.single (κ x, i) r :=
    Finsupp.mapDomain_single
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e]
  refine (FlavourLevels.levelMap_single_apply (isSummable_hat c') x i r (ν y) j).trans ?_
  rw [h]
  exact (FlavourLevels.levelMap_single_apply (isSummable_hat c) (κ x) i r y j).symm

end Part

variable {X : BasedThreeManifold} {s t : X.SpinClass} (n : FloerVertex X .hat s)

variable {n} in
/-- The vertex with another structure. -/
abbrev withClass (n : FloerVertex X .hat s) (ht : n.diagram.IsAdmissibleFor .hat t) :
    FloerVertex X .hat t :=
  ⟨n.diagram, n.path, n.inclusion_basepoint, ht, n.mem_generic⟩

/-- The chains on all generators of a diagram, in the hat flavour. -/
abbrev TotalChains : Type :=
  ↥(univ : Set n.diagram.Generator) × ↥Flavour.hat.levels →₀ ZMod 2

/-- The complex of all generators of a diagram, in the hat flavour. -/
abbrev totalComplex : VariableComplex.{0, 0} (ZMod 2) where
  carrier := TotalChains n
  variableMap := lowerLevel (ZMod 2) ↥(univ : Set n.diagram.Generator) Flavour.hat.levels
  differential := levelDifferential (fun x y : ↥(univ : Set n.diagram.Generator) =>
    levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
      n.diagram.basepoint n.path x.1.1 y.1.1) Flavour.hat.levels

/-- The generators of one structure among all generators. -/
def member (x : n.diagram.spinGenerators s) : ↥(univ : Set n.diagram.Generator) :=
  ⟨x.1, trivial⟩

/-- Different generators stay different. -/
theorem injective_member : Injective (member n) := fun _ _ h =>
  Subtype.ext (congrArg (fun q => q.1) h)

/-- No discs join generators with different structures. -/
theorem levelCount_eq_zero {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {x y : D.Generator} (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators t) (hst : s ≠ t)
    (i : ℤ) : levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      x.1 y.1 i = 0 := by
  rw [levelCount]
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ =>
      absurd (SpinClass.eq_of_mem_spinGenerators_of_whitneyClass D hx hy φ) hst

/-- No discs join the generators of one structure with the others. -/
theorem levelCount_member (x : n.diagram.spinGenerators s)
    {z : ↥(univ : Set n.diagram.Generator)} (hz : z ∉ range (member n)) (i : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
        n.diagram.basepoint n.path (member n x).1.1 z.1.1 i = 0 ∧
      levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
        n.diagram.basepoint n.path z.1.1 (member n x).1.1 i = 0 := by
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators n.diagram z.1
  have hts : t ≠ s := by
    rintro rfl
    exact hz ⟨⟨z.1, ht⟩, rfl⟩
  exact ⟨levelCount_eq_zero x.2 ht hts.symm i, levelCount_eq_zero ht x.2 hts i⟩

/-- The complex of one structure is a part of that of all generators. -/
theorem isEquivariantChainMap_member :
    IsEquivariantChainMap n.chainU n.chainDifferential (totalComplex n).variableMap
        (totalComplex n).differential (chainsOn (ZMod 2) Flavour.hat.levels (member n)) ∧
      IsEquivariantChainMap (totalComplex n).variableMap (totalComplex n).differential n.chainU
        n.chainDifferential (partOn (ZMod 2) Flavour.hat.levels (injective_member n)) :=
  isEquivariantChainMap_of_part (L := Flavour.hat.levels)
    (c := fun x y : n.diagram.spinGenerators s => levelCount SymmetricProductSpace.mk
      (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1)
    (c' := fun x y : ↥(univ : Set n.diagram.Generator) => levelCount SymmetricProductSpace.mk
      (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1)
    (injective_member n) (fun _ _ _ => rfl) fun x _ hz => levelCount_member n x hz

/-- The complex of one structure in that of all generators. -/
def inclusion : vertexComplex n ⟶ totalComplex n :=
  VariableComplex.homMk (C := vertexComplex n) (C' := totalComplex n) _
    (isEquivariantChainMap_member n).1

/-- The part of the chains in the generators of one structure. -/
def projection : totalComplex n ⟶ vertexComplex n :=
  VariableComplex.homMk (C := totalComplex n) (C' := vertexComplex n) _
    (isEquivariantChainMap_member n).2

/-- The morphism of a finite sum. -/
theorem homMk_sum {C C' : VariableComplex.{0, 0} (ZMod 2)} {ι : Type*} (T : Finset ι)
    (φ : ι → (C.carrier →ₗ[ZMod 2] C'.carrier)) (hφ : ∀ i, IsEquivariantChainMap C.variableMap
      C.differential C'.variableMap C'.differential (φ i)) :
    ∃ h, VariableComplex.homMk (∑ i ∈ T, φ i) h = ∑ i ∈ T, VariableComplex.homMk (φ i) (hφ i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨.zero, rfl⟩
  | insert i T hi ih =>
    obtain ⟨h, e⟩ := ih
    have key : ∀ ψ, ψ = φ i + ∑ i ∈ T, φ i → ∃ h', VariableComplex.homMk ψ h' =
        ∑ i ∈ insert i T, VariableComplex.homMk (φ i) (hφ i) := by
      rintro _ rfl
      refine ⟨(hφ i).add h, (homMk_add (hφ i) h).trans ?_⟩
      rw [e, Finset.sum_insert hi]
    exact key _ (Finset.sum_insert hi)

variable {n} in
/-- **The complex of all generators is the sum** of those of the structures of the generators. -/
theorem exists_sum_projection (hadm : ∀ t, n.diagram.IsAdmissibleFor .hat t) :
    ∃ T : Finset X.SpinClass, ∑ t ∈ T, projection (withClass n (hadm t)) ≫
      inclusion (withClass n (hadm t)) = 𝟙 (totalComplex n) := by
  have := AnalyticBridge.finite_generator n.diagram
  choose τ hτ hτ' using fun x => SpinClass.existsUnique_mem_spinGenerators n.diagram x
  let T := (finite_range τ).toFinset
  obtain ⟨h₀, e⟩ := homMk_sum (C := totalComplex n) (C' := totalComplex n) T _ fun t =>
    (isEquivariantChainMap_member (withClass n (hadm t))).1.comp
      (isEquivariantChainMap_member (withClass n (hadm t))).2
  have hid := sum_chainsOn_comp_partOn (R := ZMod 2) (L := Flavour.hat.levels)
    (G' := ↥(univ : Set n.diagram.Generator)) (G := fun t => n.diagram.spinGenerators t)
    (ν := fun t => member (withClass n (hadm t)))
    (fun t => injective_member (withClass n (hadm t))) (T := T)
    (fun x => ⟨τ x.1, by simp [T], ⟨x.1, hτ x.1⟩, rfl⟩) fun t u x ⟨y, hy⟩ => by
      have hyx : y.1 = x.1 := congrArg Subtype.val hy
      exact (hτ' _ _ (hyx ▸ y.2)).trans (hτ' _ _ x.2).symm
  exact ⟨T, e.symm.trans ((VariableComplex.homMk_eq_iff _ .id).2 ((congrArg
    (AreEquivariantlyHomotopic _ _ _ _ · LinearMap.id) hid).mpr
      IsEquivariantChainMap.id.homotopic))⟩

end RefinedNotions

end
