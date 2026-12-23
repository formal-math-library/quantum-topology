/-
The operators of lattice fermions on a torus as the algebra of a quantum lattice system.
-/
import Canon.Lemmas.SharedLemmas.Switch.HallConductance.TorusModel
import Canon.Lemmas.FurtherTheory.ChargeAction
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra

/-!
# The Fock space of a torus as a tensor product over its sites

In the basis of occupation numbers the Fock space of `m` fermions at each site of a torus is the
tensor product over the sites of spaces of dimension `2 ^ m`.  So its operators are a quasi-local
algebra, and the charges of the sites are on-site charges.  The local algebras of the fermions are
others: an operator that moves a fermion between two sites acts on the sites between them in the
order of the modes.

* `SharedLemmas.isQuasiLocalAlgebra_comp`: a quasi-local algebra of finitely many sites.
* `SharedLemmas.HallTorus.embed`, `isQuasiLocalAlgebra_embed`: the one of the torus.
* `SharedLemmas.HallTorus.siteNumber`, `embed_siteNumber`: the charges of the sites.
-/

open Finset Quantum Quantum.Lattice

namespace SharedLemmas

/-- The operators of all the sites are included as they are. -/
theorem includeOp_univ {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} (hd : ∀ x, 1 ≤ d x)
    (a : VolumeOp d univ) : includeOp (subset_univ univ) a = a := by
  obtain ⟨A, _, ι, hι⟩ := exists_isQuasiLocalAlgebra d hd
  exact hι.injective univ (hι.apply_includeOp _ a)

/-- On finitely many sites every copy of the algebra of all the sites is a quasi-local algebra. -/
theorem isQuasiLocalAlgebra_comp {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (hd : ∀ x, 1 ≤ d x) {B : Type*} [CStarAlgebra B] (φ : VolumeOp d univ ≃⋆ₐ[ℂ] B) :
    IsQuasiLocalAlgebra d fun X =>
      (φ : VolumeOp d univ →⋆ₐ[ℂ] B).comp (includeHom (subset_univ X)) := by
  obtain ⟨A, _, ι, hι⟩ := exists_isQuasiLocalAlgebra d hd
  have h : ∀ X (a : VolumeOp d X), ι univ (includeOp (subset_univ X) a) = ι X a :=
    fun X a => hι.apply_includeOp _ a
  refine ⟨fun X a b hab => hι.injective X ?_, fun {X Λ} hX a => ?_, fun b => subset_closure ?_⟩
  · rw [← h X a, ← h X b]
    exact congrArg (ι univ) (by simpa using hab)
  · suffices includeOp (subset_univ Λ) (includeOp hX a) = includeOp (subset_univ X) a by
      simp [this]
    exact hι.injective univ (by rw [h, h, hι.apply_includeOp])
  · refine Set.mem_iUnion.2 ⟨univ, φ.symm b, ?_⟩
    simp [includeOp_univ hd]

/-- The operator of a volume that multiplies every configuration by a number. -/
noncomputable def diagonalOp {V : Type*} [DecidableEq V] {d : V → ℕ} {X : Finset V}
    (f : (∀ x : X, Fin (d x)) → ℂ) : VolumeOp d X :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal f)

/-- A diagonal operator of a volume is a diagonal operator of a larger one. -/
theorem includeOp_diagonalOp {V : Type*} [DecidableEq V] {d : V → ℕ} {X Λ : Finset V} (h : X ⊆ Λ)
    (f : (∀ x : X, Fin (d x)) → ℂ) :
    includeOp h (diagonalOp f) = diagonalOp (d := d) fun u => f fun x => u ⟨x, h x.2⟩ := by
  rw [includeOp, localOpOn, diagonalOp, diagonalOp, StarAlgEquiv.symm_apply_apply]
  congr 1
  ext u v
  simp only [Matrix.of_apply, Matrix.diagonal_apply, mem_filter, mem_univ, true_and]
  by_cases huv : u = v
  · simp [huv]
  · rw [if_neg huv]
    split_ifs with h1 h2
    · exact absurd (funext fun i : Λ => (em ((i : V) ∈ X)).elim
        (fun hi => congrFun h2 ⟨i, hi⟩) (h1 i)) huv
    · rfl
    · rfl

namespace HallTorus

open Quantum.HallTorus

variable {L m : ℕ} [NeZero L]

/-- A mode is a site and an orbital. -/
noncomputable def modeEquiv : Mode L m ≃ (Fin 2 → ZMod L) × Fin m :=
  .ofBijective (fun p => (siteOf p, (ofLex (ofLex p).2).2)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p q h => ?_, by simp [ZMod.card, sq, mul_assoc]⟩
    obtain ⟨hs, ho⟩ := Prod.mk.inj h
    have h0 := congrFun hs 0
    have h1 := congrFun hs 1
    simp only [siteOf, Matrix.cons_val_zero, Matrix.cons_val_one, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (Fin.is_lt _)] at h0 h1
    exact ofLex.injective (Prod.ext (Fin.ext h0) (ofLex.injective (Prod.ext (Fin.ext h1) ho)))

variable (m) in
/-- The sets of orbitals as the states of a site. -/
noncomputable def orbitalEquiv : Finset (Fin m) ≃ Fin (2 ^ m) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The sets of modes as the configurations of the torus. -/
noncomputable def configEquiv :
    Finset (Mode L m) ≃ (↥(univ : Finset (Fin 2 → ZMod L)) → Fin (2 ^ m)) where
  toFun S x := orbitalEquiv m (univ.filter fun o => modeEquiv.symm (x, o) ∈ S)
  invFun c := univ.filter fun p =>
    (modeEquiv p).2 ∈ (orbitalEquiv m).symm (c ⟨(modeEquiv p).1, mem_univ _⟩)
  left_inv S := by ext p; simp
  right_inv c := funext fun x => by simp

variable (L m) in
/-- The operators of all the sites as the operators on the Fock space. -/
noncomputable def fockEquiv :
    VolumeOp (fun _ : Fin 2 → ZMod L => 2 ^ m) univ ≃⋆ₐ[ℂ] Observable L m :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ configEquiv.symm).conjStarAlgEquiv

variable (L m) in
/-- The operators of a set of sites as operators on the Fock space. -/
noncomputable def embed (X : Finset (Fin 2 → ZMod L)) :
    VolumeOp (fun _ => 2 ^ m) X →⋆ₐ[ℂ] Observable L m :=
  (fockEquiv L m : VolumeOp (fun _ => 2 ^ m) univ →⋆ₐ[ℂ] Observable L m).comp
    (includeHom (subset_univ X))

/-- The operators on the Fock space are the quasi-local algebra of the torus. -/
theorem isQuasiLocalAlgebra_embed : IsQuasiLocalAlgebra (fun _ => 2 ^ m) (embed L m) :=
  isQuasiLocalAlgebra_comp (fun _ => Nat.one_le_two_pow) (fockEquiv L m)

/-- Diagonal operators of the torus are diagonal on the Fock space. -/
theorem fockEquiv_diagonalOp (f : (↥(univ : Finset (Fin 2 → ZMod L)) → Fin (2 ^ m)) → ℂ) :
    fockEquiv L m (diagonalOp f) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun S => f (configEquiv S)) := by
  ext v S
  simp [fockEquiv, diagonalOp, Matrix.mulVec_diagonal]

/-- The number of particles at a site. -/
noncomputable def siteNumber (x : Fin 2 → ZMod L) : VolumeOp (fun _ => 2 ^ m) {x} :=
  diagonalOp fun c => (((orbitalEquiv m).symm (c ⟨x, mem_singleton_self x⟩)).card : ℂ)

/-- The number of particles at a site is its charge. -/
theorem embed_siteNumber (x : Fin 2 → ZMod L) :
    embed L m {x} (siteNumber x) = Fermion.charge (siteModes {x}) := by
  show fockEquiv L m (includeHom (subset_univ {x}) (siteNumber x)) = _
  rw [includeHom_apply, siteNumber, includeOp_diagonalOp, fockEquiv_diagonalOp,
    Fermion.charge_eq_diagonal]
  refine congrArg _ (congrArg _ (funext fun S => congrArg Nat.cast ?_))
  have hp : ∀ p ∈ (siteModes {x}).filter (· ∈ S), modeEquiv.symm (x, (modeEquiv p).2) = p :=
    fun p hp => by
      have h : siteOf p = x := by simpa [siteModes] using (mem_filter.1 hp).1
      exact modeEquiv.symm_apply_eq.2 (Prod.ext h.symm rfl)
  refine card_nbij' (fun o => modeEquiv.symm (x, o)) (fun p => (modeEquiv p).2) (fun o ho => ?_)
    (fun p h => ?_) (fun o _ => by simp) hp
  · have h : siteOf (modeEquiv.symm (x, o)) = x :=
      congrArg Prod.fst (modeEquiv.apply_symm_apply (x, o))
    simpa [configEquiv, siteModes, h] using ho
  · simpa [configEquiv, hp p h] using (mem_filter.1 h).2

/-- The charge of a set of sites is that of the fermions on it. -/
theorem regionCharge_siteNumber (X : Finset (Fin 2 → ZMod L)) :
    regionCharge (isQuasiLocalAlgebra_embed (m := m)) siteNumber X =
      Fermion.charge (siteModes X) := by
  rw [charge_siteModes, regionCharge]
  exact sum_congr rfl fun x _ => embed_siteNumber x

/-- The embedding of the operators of all the sites. -/
theorem embed_univ_symm (a : Observable L m) : embed L m univ ((fockEquiv L m).symm a) = a := by
  show fockEquiv L m (includeHom (subset_univ univ) ((fockEquiv L m).symm a)) = a
  rw [includeHom_apply, includeOp_univ fun _ => Nat.one_le_two_pow, StarAlgEquiv.apply_symm_apply]

variable (L m) in
/-- The charges of the sites act on the Fock space. -/
theorem exists_isChargeAction :
    ∃ ρ, IsChargeAction (isQuasiLocalAlgebra_embed (L := L) (m := m)) siteNumber ρ := by
  refine FurtherTheory.exists_chargeAction _ (fun x => IsSelfAdjoint.map (isSelfAdjoint_iff.2 ?_)
    (Matrix.toEuclideanCLM (𝕜 := ℂ))) fun x z hz => ?_
  · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    exact congrArg _ (funext fun c => by simp)
  · rw [siteNumber, diagonalOp, AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (𝕜 := ℂ)),
      spectrum_diagonal] at hz
    obtain ⟨c, rfl⟩ := hz
    exact ⟨_, (Int.cast_natCast _).symm⟩

/-- The action of the charges fixes what conserves the total charge. -/
theorem apply_eq_of_commute_charge {ρ : ℝ → (Observable L m ≃⋆ₐ[ℂ] Observable L m)}
    (hρ : IsChargeAction isQuasiLocalAlgebra_embed siteNumber ρ) {a : Observable L m}
    (ha : Commute (Fermion.charge univ) a) (φ : ℝ) : ρ φ a = a := by
  have h := hρ.apply_local φ univ ((fockEquiv L m).symm a)
  rw [embed_univ_symm, regionCharge_siteNumber] at h
  rw [h]
  exact CommutingProjector.heisenberg_eq_self (by simpa [siteModes] using ha) φ

end HallTorus

end SharedLemmas
