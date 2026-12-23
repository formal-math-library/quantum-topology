/-
The charge of a finite region in a Hall system and in a quasi-local algebra.
-/
import Canon.Lemmas.Quantum.CommutingProjector.Charge
import Canon.Lemmas.Quantum.HallConductance.System
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Canon.Quantum.Lattice.KuboHall

/-!
# The two charges of a finite region

`LatticeDynamics.HallSystem.chargeOn` is the charge of a finite set of sites in a charged net of
any C*-algebra, `Quantum.Lattice.regionCharge` the one of on-site charges in a quasi-local algebra.
On a quasi-local algebra they are the same notion: the charges of a Hall system of local elements
are those of exactly one family of on-site charges, and self-adjoint on-site charges with integer
eigenvalues come from a Hall system with any given charge-conserving terms of bounded range.

* `SharedLemmas.chargeOn_eq_regionCharge_iff`: when the two agree.
* `SharedLemmas.existsUnique_chargeOn_eq_regionCharge`: from a Hall system to on-site charges.
* `SharedLemmas.exists_hallSystem_chargeOn_eq_regionCharge`: from on-site charges to a Hall system.
-/

open LatticeDynamics Quantum.Lattice

namespace SharedLemmas

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {κ : Type*}

/-- On a quasi-local algebra the charges of regions of a Hall system are those of the on-site
charges `Q` exactly if its charge at every site is the image of that of `Q`. -/
theorem chargeOn_eq_regionCharge_iff (hι : IsQuasiLocalAlgebra d ι) (D : HallSystem V A κ)
    (Q : ∀ j, VolumeOp d {j}) :
    D.chargeOn = regionCharge hι Q ↔ ∀ j, D.q j = ι {j} (Q j) := by
  refine ⟨fun h j => ?_, fun h => funext fun X => Finset.sum_congr rfl fun j _ => h j⟩
  simpa [HallSystem.chargeOn, regionCharge] using congrFun h {j}

/-- A Hall system whose one-site algebras lie in those of a quasi-local algebra has the charges of
regions of exactly one family of on-site charges. -/
theorem existsUnique_chargeOn_eq_regionCharge (hι : IsQuasiLocalAlgebra d ι)
    (D : HallSystem V A κ) (hD : ∀ j, D.P {j} ≤ localRange ι {j}) :
    ∃! Q : ∀ j, VolumeOp d {j}, D.chargeOn = regionCharge hι Q := by
  choose Q hQ using fun j => hD j (D.charged.charge_mem j)
  refine ⟨Q, (chargeOn_eq_regionCharge_iff hι D Q).2 fun j => (hQ j).symm, fun Q' h => ?_⟩
  exact funext fun j => hι.injective _
    (((chargeOn_eq_regionCharge_iff hι D Q').1 h j).symm.trans (hQ j).symm)

/-- With self-adjoint on-site charges, the centraliser of the charge of a region consists of what
commutes with it. -/
theorem mem_centralizer_regionCharge (hι : IsQuasiLocalAlgebra d ι) {Q : ∀ j, VolumeOp d {j}}
    (hQ : ∀ j, IsSelfAdjoint (Q j)) (S : Finset V) (a : A) :
    a ∈ StarSubalgebra.centralizer ℂ {regionCharge hι Q S} ↔ Commute (regionCharge hι Q S) a := by
  have h : IsSelfAdjoint (regionCharge hι Q S) :=
    CommutingProjector.isSelfAdjoint_chargeSum (fun j => (hQ j).map (ι {j})) S
  simp [StarSubalgebra.mem_centralizer_iff, h.star_eq, Commute, SemiconjBy]

/-- The local elements of a quasi-local algebra that conserve the charge of their support form a
charged net, if the on-site charges are self-adjoint with integer eigenvalues. -/
theorem isChargedNet_conserving (hι : IsQuasiLocalAlgebra d ι) {Q : ∀ j, VolumeOp d {j}}
    (hQ : ∀ j, IsSelfAdjoint (Q j)) (hz : ∀ j, ∀ z ∈ spectrum ℂ (Q j), ∃ n : ℤ, z = n) :
    IsChargedNet (fun S => localRange ι S ⊓ StarSubalgebra.centralizer ℂ {regionCharge hι Q S})
      fun j => ι {j} (Q j) := by
  have hnet := hι.isLocalNet_localRange
  have hmem : ∀ j, ι {j} (Q j) ∈ localRange ι {j} := fun j => apply_mem_localRange _ _
  have hcent := mem_centralizer_regionCharge hι hQ
  refine ⟨⟨fun S T h a ha => ⟨hnet.mono h ha.1, (hcent T a).2 ?_⟩,
    fun S T h a ha b hb => hnet.commute h a ha.1 b hb.1, fun S => ?_⟩,
    fun j => (hQ j).map (ι {j}), fun j => ⟨hmem j, (hcent _ _).2 ?_⟩, fun j => ?_,
    fun S a ha => (hcent S a).1 ha.2⟩
  · have h' : regionCharge hι Q T = regionCharge hι Q (T \ S) + regionCharge hι Q S :=
      (Finset.sum_sdiff h).symm
    rw [h']
    exact (hnet.commute Finset.sdiff_disjoint _ (CommutingProjector.chargeSum_mem hnet hmem _) _
      ha.1).add_left ((hcent S a).1 ha.2)
  · have h : {a : A | Commute (regionCharge hι Q S) a} =
        (StarSubalgebra.centralizer ℂ {regionCharge hι Q S} : Set A) :=
      Set.ext fun a => (hcent S a).symm
    refine (hnet.isClosed S).inter ?_
    rw [← h]
    exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  · simp [regionCharge]
  · have h := CommutingProjector.exp_two_pi_eq_one ((hQ j).map (ι {j})) fun z h =>
      hz j z (AlgHom.spectrum_apply_subset (ι {j}).toAlgHom (Q j) h)
    rw [← h]
    congr 2
    push_cast
    ring

/-- Self-adjoint on-site charges with integer eigenvalues have the charges of regions of a Hall
system, in any geometry and with any given self-adjoint local terms of bounded range that conserve
the charge of their support. -/
theorem exists_hallSystem_chargeOn_eq_regionCharge (hι : IsQuasiLocalAlgebra d ι)
    {Q : ∀ j, VolumeOp d {j}} (hQ : ∀ j, IsSelfAdjoint (Q j))
    (hz : ∀ j, ∀ z ∈ spectrum ℂ (Q j), ∃ n : ℤ, z = n) (G : SiteGeometry V) (S : κ → Finset V)
    (anchor : κ → V) (R : ℕ) (hS : ∀ i, S i ⊆ G.ball (anchor i) R)
    (h : ∀ i, VolumeOp d (S i)) (hsa : ∀ i, IsSelfAdjoint (h i))
    (hc : ∀ i, Commute (regionCharge hι Q (S i)) (ι (S i) (h i))) :
    ∃ D : HallSystem V A κ, D.G = G ∧ D.S = S ∧ (D.h = fun i => ι (S i) (h i)) ∧
      D.chargeOn = regionCharge hι Q := by
  exact ⟨⟨G, _, _, S, anchor, fun i => ι (S i) (h i), R, isChargedNet_conserving hι hQ hz, hS,
    fun i => ⟨apply_mem_localRange _ _, (mem_centralizer_regionCharge hι hQ _ _).2 (hc i)⟩,
    fun i => (hsa i).map (ι (S i))⟩, rfl, rfl, rfl, rfl⟩

end SharedLemmas
