import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialDegree
import Canon.Other.Proofs.LinkHomology.Khovanov.Resolution
import Mathlib.LinearAlgebra.StdBasis

/-!
# Chains supported on sets of generators

Linear maps between brackets are compared on single generators. A map that sends generators of
one bidegree to chains of a shifted bidegree commutes with the projections to the bidegrees, and
the image of a span of generators under it is homogeneous.
-/

namespace Canon.LinkHomology

open KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' : UnorientedDiagram} {P Q : KhovanovGenerator D → Prop}

/-- The projection keeps the coefficients on the support and kills the others. -/
theorem supportProjection_apply [DecidablePred P] (v : KhovanovGenerator D → R)
    (g : KhovanovGenerator D) :
    supportProjection R D P v g = if P g then v g else 0 := by
  by_cases h : P g <;> simp [supportProjection, h]

/-- The projection lands in the supported chains. -/
theorem supportProjection_mem [DecidablePred P] (v : KhovanovGenerator D → R) :
    supportProjection R D P v ∈ supportedChains R D P := fun g hg => by
  simp [supportProjection_apply, hg]

/-- The projection fixes the supported chains. -/
theorem supportProjection_of_mem [DecidablePred P] {v : KhovanovGenerator D → R}
    (hv : v ∈ supportedChains R D P) : supportProjection R D P v = v := by
  ext g
  by_cases h : P g <;> simp [supportProjection_apply, h, hv g]

/-- The projection kills the chains supported on a disjoint set. -/
theorem supportProjection_eq_zero [DecidablePred P] {v : KhovanovGenerator D → R}
    (hv : v ∈ supportedChains R D Q) (h : ∀ g, P g → ¬ Q g) : supportProjection R D P v = 0 := by
  ext g
  by_cases hP : P g <;> simp [supportProjection_apply, hP]
  exact hv g (h g hP)

/-- A multiple of a generator in the support is a supported chain. -/
theorem single_mem_supportedChains {g : KhovanovGenerator D} (h : P g) (r : R) :
    Pi.single g r ∈ supportedChains R D P := fun g' hg' => by
  rw [Pi.single_eq_of_ne]
  rintro rfl
  exact hg' h

/-- The projection of a multiple of a generator. -/
theorem supportProjection_single [DecidablePred P] (g : KhovanovGenerator D) (r : R) :
    supportProjection R D P (Pi.single g r) = if P g then Pi.single g r else 0 := by
  split_ifs with h
  · exact supportProjection_of_mem (single_mem_supportedChains h r)
  · ext g'
    by_cases hg : g' = g
    · subst hg; simp [supportProjection_apply, h]
    · simp [supportProjection_apply, Pi.single_eq_of_ne hg]

/-- A chain is the combination of the generators with its coefficients. -/
theorem sum_single_smul (v : KhovanovGenerator D → R) : ∑ g, v g • Pi.single g (1 : R) = v := by
  ext g
  simp [Finset.sum_apply, Pi.single_apply]

/-- Two linear maps agree on supported chains if they agree on the generators in the support. -/
theorem eqOn_supportedChains {M : Type*} [AddCommGroup M] [Module R M]
    {T T' : (KhovanovGenerator D → R) →ₗ[R] M}
    (h : ∀ g, P g → T (Pi.single g 1) = T' (Pi.single g 1)) {v : KhovanovGenerator D → R}
    (hv : v ∈ supportedChains R D P) : T v = T' v := by
  rw [← sum_single_smul v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : P g
  · rw [map_smul, map_smul, h g hg]
  · simp [hv g hg]

/-- A linear map sends supported chains into a submodule if it sends the generators in the support
there. -/
theorem map_mem_of_mem_supportedChains {M : Type*} [AddCommGroup M] [Module R M]
    {T : (KhovanovGenerator D → R) →ₗ[R] M} {X : Submodule R M}
    (h : ∀ g, P g → T (Pi.single g 1) ∈ X) {v : KhovanovGenerator D → R}
    (hv : v ∈ supportedChains R D P) : T v ∈ X := by
  rw [← sum_single_smul v, map_sum]
  refine Submodule.sum_mem _ fun g _ => ?_
  by_cases hg : P g
  · rw [map_smul]; exact X.smul_mem _ (h g hg)
  · simp [hv g hg]

/-- A matrix sends a generator to its column. -/
theorem mulVecLin_single (K : KhovanovGenerator D' → KhovanovGenerator D → R)
    (g : KhovanovGenerator D) (g' : KhovanovGenerator D') :
    Matrix.mulVecLin (Matrix.of K) (Pi.single g 1) g' = K g' g := by
  simp [Matrix.mulVec_single]

/-- A matrix whose only entry in the column of a generator is a `1` sends it to a generator. -/
theorem mulVecLin_ite_single {p : KhovanovGenerator D' → KhovanovGenerator D → Prop}
    [∀ g' g, Decidable (p g' g)] {g : KhovanovGenerator D} {g₀ : KhovanovGenerator D'}
    (h : ∀ g', p g' g ↔ g' = g₀) :
    Matrix.mulVecLin (Matrix.of fun g' g => if p g' g then (1 : R) else 0) (Pi.single g 1) =
      Pi.single g₀ 1 := by
  ext g'
  rw [mulVecLin_single]
  simp [h, Pi.single_apply]

/-- The differential of a generator has the cube's coefficients. -/
theorem bracketDifferential_single (h t : R) (g g' : KhovanovGenerator D) :
    bracketDifferential R D h t (Pi.single g 1) g' = differentialCoeff h t g g' :=
  mulVecLin_single _ g g'

variable (R) in
/-- A map of brackets that raises the bidegree of every generator by `s`. -/
def RaisesBidegree (T : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R))
    (s : ℤ × ℤ) : Prop :=
  ∀ g, T (Pi.single g 1) ∈
    bracketChains R D' ((g.bracketHeight, g.bracketDegree) + s)

/-- Shifts of bidegree add under composition. -/
theorem RaisesBidegree.comp {D'' : UnorientedDiagram}
    {T : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)}
    {U : (KhovanovGenerator D' → R) →ₗ[R] (KhovanovGenerator D'' → R)} {s u : ℤ × ℤ}
    (hT : RaisesBidegree R T s) (hU : RaisesBidegree R U u) :
    RaisesBidegree R (U ∘ₗ T) (s + u) := fun g => by
  rw [← add_assoc]
  show U (T (Pi.single g 1)) ∈ _
  refine map_mem_of_mem_supportedChains (T := U) (fun g' hg' => ?_) (hT g)
  convert hU g' using 2
  rw [hg'.1, hg'.2]

/-- A sum of maps of one bidegree has that bidegree. -/
theorem RaisesBidegree.add {T U : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)}
    {s : ℤ × ℤ} (hT : RaisesBidegree R T s) (hU : RaisesBidegree R U s) :
    RaisesBidegree R (T + U) s := fun g => Submodule.add_mem _ (hT g) (hU g)

/-- The negative of a map has its bidegree. -/
theorem RaisesBidegree.neg {T : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)}
    {s : ℤ × ℤ} (hT : RaisesBidegree R T s) : RaisesBidegree R (-T) s := fun g =>
  Submodule.neg_mem _ (hT g)

/-- The identity has bidegree zero. -/
theorem raisesBidegree_id : RaisesBidegree R (LinearMap.id : (KhovanovGenerator D → R) →ₗ[R] _) 0 :=
  fun g => by
    rw [add_zero, LinearMap.id_apply]
    exact single_mem_supportedChains ⟨rfl, rfl⟩ 1

/-- A projection to a set of generators has bidegree zero. -/
theorem raisesBidegree_supportProjection (P : KhovanovGenerator D → Prop) [DecidablePred P] :
    RaisesBidegree R (supportProjection R D P) 0 := fun g => by
  rw [supportProjection_single]
  split_ifs
  · exact raisesBidegree_id g
  · exact Submodule.zero_mem _

/-- The differential of a planar bracket at `h = t = 0` has bidegree `(1, 0)`. -/
theorem raisesBidegree_bracketDifferential (hD : D.IsPlanar) :
    RaisesBidegree R (bracketDifferential R D 0 0) (1, 0) := fun g g' hg' => by
  rw [bracketDifferential_single]
  by_contra hne
  obtain ⟨h₁, h₂⟩ := degree_of_differentialCoeff_ne_zero hD hne
  exact hg' ⟨h₁, h₂.trans (add_zero _).symm⟩

/-- A map of bidegree `s` sends the chains of bidegree `p` to those of bidegree `p + s`. -/
theorem RaisesBidegree.map_mem {T : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)}
    {s : ℤ × ℤ} (hT : RaisesBidegree R T s) {p : ℤ × ℤ} {v : KhovanovGenerator D → R}
    (hv : v ∈ bracketChains R D p) : T v ∈ bracketChains R D' (p + s) :=
  map_mem_of_mem_supportedChains (fun g hg => by convert hT g using 2; rw [hg.1, hg.2]) hv

/-- The projection to one bidegree. -/
def bidegreePart (p : ℤ × ℤ) :
    (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D → R) :=
  supportProjection R D fun g => g.bracketHeight = p.1 ∧ g.bracketDegree = p.2

/-- The projection to a bidegree lands in its chain group. -/
theorem bidegreePart_mem (p : ℤ × ℤ) (v : KhovanovGenerator D → R) :
    bidegreePart p v ∈ bracketChains R D p := supportProjection_mem v

/-- The projection to a bidegree fixes its chain group. -/
theorem bidegreePart_of_mem {p : ℤ × ℤ} {v : KhovanovGenerator D → R}
    (hv : v ∈ bracketChains R D p) : bidegreePart p v = v := supportProjection_of_mem hv

/-- A map of bidegree `s` commutes with the projections, shifted by `s`. -/
theorem RaisesBidegree.bidegreePart_apply
    {T : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)}
    {s : ℤ × ℤ} (hT : RaisesBidegree R T s) (p : ℤ × ℤ) (v : KhovanovGenerator D → R) :
    bidegreePart (p + s) (T v) = T (bidegreePart p v) := by
  have hext : bidegreePart (p + s) ∘ₗ T = T ∘ₗ bidegreePart (D := D) p := by
    refine LinearMap.ext fun w => eqOn_supportedChains (P := fun _ => True) (fun g _ => ?_)
      fun _ hg => absurd trivial hg
    simp only [LinearMap.comp_apply, bidegreePart, supportProjection_single]
    split_ifs with hg
    · refine supportProjection_of_mem ?_
      simpa [bracketChains, hg.1, hg.2] using hT g
    · rw [map_zero]
      refine supportProjection_eq_zero (hT g) fun g' hg' hg'' => hg ?_
      simp only [Prod.fst_add, Prod.snd_add] at hg' hg''
      constructor <;> omega
  exact congr($hext v)

/-- The image of a span of generators under a map that shifts bidegrees is homogeneous. -/
theorem RaisesBidegree.iSup_inf_map
    {T : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)}
    {s : ℤ × ℤ} (hT : RaisesBidegree R T s) (P : KhovanovGenerator D → Prop) :
    ⨆ p, (supportedChains R D P).map T ⊓ bracketChains R D' p = (supportedChains R D P).map T := by
  refine le_antisymm (iSup_le fun p => inf_le_left) (Submodule.map_le_iff_le_comap.2 fun v hv => ?_)
  show T v ∈ ⨆ p, (supportedChains R D P).map T ⊓ bracketChains R D' p
  refine map_mem_of_mem_supportedChains (T := T) (fun g hg => ?_) hv
  exact Submodule.mem_iSup_of_mem _
    ⟨Submodule.mem_map_of_mem (single_mem_supportedChains hg 1), hT g⟩

/-- A span of generators is homogeneous. -/
theorem iSup_inf_supportedChains (P : KhovanovGenerator D → Prop) :
    ⨆ p, supportedChains R D P ⊓ bracketChains R D p = supportedChains R D P := by
  have h := (raisesBidegree_id (R := R) (D := D)).iSup_inf_map P
  rwa [Submodule.map_id] at h

/-- A sum of homogeneous submodules is homogeneous. -/
theorem iSup_inf_sup {R κ M : Type*} [Ring R] [AddCommGroup M] [Module R M] {C : κ → Submodule R M}
    {X Y : Submodule R M} (hX : ⨆ p, X ⊓ C p = X) (hY : ⨆ p, Y ⊓ C p = Y) :
    ⨆ p, (X ⊔ Y) ⊓ C p = X ⊔ Y := by
  refine le_antisymm (iSup_le fun p => inf_le_left) (sup_le ?_ ?_)
  · exact hX.symm.le.trans (iSup_mono fun p => inf_le_inf_right _ le_sup_left)
  · exact hY.symm.le.trans (iSup_mono fun p => inf_le_inf_right _ le_sup_right)

end Canon.LinkHomology
