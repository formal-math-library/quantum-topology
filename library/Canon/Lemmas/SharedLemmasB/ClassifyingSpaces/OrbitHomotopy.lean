/-
Homotopy orbit spaces over equivariantly homotopy equivalent spaces.
-/
import Canon.Lemmas.Topology.ClassifyingMap

/-!
# Homotopy orbits over two universal spaces

Let `E` and `E'` be the total spaces of two universal principal bundles of a group `G`.  For every
space `X` with an action of `G` the orbit spaces of `E × X` and `E' × X` are homotopy equivalent.

## Main results

* `SharedLemmasB.nonempty_homotopyEquiv_orbits`.
-/

open Set Function Topology unitInterval

noncomputable section

namespace SharedLemmasB

/-- The pairs `(e, x)` and `(g • e, g • x)` are in one orbit. -/
def DiagonalRel (G E X : Type*) [Group G] [MulAction G E] [MulAction G X] (p q : E × X) : Prop :=
  ∃ g : G, q = (g • p.1, g • p.2)

variable {G : Type*} [Group G] {E E' X : Type*} [TopologicalSpace E] [MulAction G E]
  [TopologicalSpace E'] [MulAction G E'] [TopologicalSpace X] [MulAction G X]

variable (X) in
/-- An equivariant map `E → E'` induces a map of the orbits of `E × X` to those of `E' × X`. -/
def orbitsMap (a : C(E, E')) (ha : ∀ (g : G) e, a (g • e) = g • a e) :
    C(Quot (DiagonalRel G E X), Quot (DiagonalRel G E' X)) where
  toFun := Quot.map (Prod.map a id) (by rintro p _ ⟨g, rfl⟩; exact ⟨g, Prod.ext (ha g p.1) rfl⟩)
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (a.continuous.prodMap continuous_id))

/-- Equivariantly homotopic maps induce homotopic maps of orbits. -/
theorem homotopic_orbitsMap {a b : C(E, E')} (ha : ∀ (g : G) e, a (g • e) = g • a e)
    (hb : ∀ (g : G) e, b (g • e) = g • b e) (H : C(E × I, E')) (H0 : ∀ e, H (e, 0) = a e)
    (H1 : ∀ e, H (e, 1) = b e) (Hg : ∀ (g : G) e t, H (g • e, t) = g • H (e, t)) :
    (orbitsMap X a ha).Homotopic (orbitsMap X b hb) := by
  let F : Quot (DiagonalRel G E X) × I → Quot (DiagonalRel G E' X) := fun p =>
    Quot.map (fun q : E × X => (H (q.1, p.2), q.2))
      (by rintro q _ ⟨g, rfl⟩; exact ⟨g, Prod.ext (Hg g q.1 p.2) rfl⟩) p.1
  have hF : Continuous F := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
    exact continuous_quot_mk.comp ((H.continuous.comp (by fun_prop)).prodMk (by fun_prop))
  refine ⟨⟨⟨fun p => F (p.2, p.1), hF.comp continuous_swap⟩, fun p => ?_, fun p => ?_⟩⟩
  · induction p using Quot.inductionOn with
    | _ p => exact congrArg (Quot.mk _) (Prod.ext (H0 p.1) rfl)
  · induction p using Quot.inductionOn with
    | _ p => exact congrArg (Quot.mk _) (Prod.ext (H1 p.1) rfl)

variable [TopologicalSpace G] [IsTopologicalGroup G] {B B' : Type*} [TopologicalSpace B]
  [TopologicalSpace B'] {p : E → B} {p' : E' → B'}

/-- The total space of a universal bundle has an equivariant map to that of every other one. -/
theorem exists_equivariantMap (hp : IsUniversalPrincipalBundle G p)
    (hp' : IsUniversalPrincipalBundle G p') :
    ∃ a : C(E, E'), ∀ (g : G) e, a (g • e) = g • a e := by
  obtain ⟨ι, ρ, c, hc⟩ := hp.1
  have := hp'.2.2.2.2
  have := (IsPrincipalBundle.of_isUniversalPrincipalBundle hp').continuousSMul
  exact (IsPrincipalBundle.of_isUniversalPrincipalBundle
    hp).exists_continuousMap_smul_of_partitionOfUnity ρ c hc

/-- An equivariant map of the total space of a universal bundle to itself induces a map of the
orbits that is homotopic to the identity. -/
theorem orbitsMap_homotopic_id (hp : IsUniversalPrincipalBundle G p) (a : C(E, E))
    (ha : ∀ (g : G) e, a (g • e) = g • a e) :
    (orbitsMap X a ha).Homotopic (ContinuousMap.id _) := by
  obtain ⟨ι, ρ, c, hc⟩ := hp.1
  have := hp.2.2.2.2
  have := (IsPrincipalBundle.of_isUniversalPrincipalBundle hp).continuousSMul
  obtain ⟨H, H0, H1, Hg⟩ := (IsPrincipalBundle.of_isUniversalPrincipalBundle
    hp).exists_homotopy_smul_of_partitionOfUnity ρ c hc a (ContinuousMap.id E) ha fun _ _ => rfl
  have h := homotopic_orbitsMap (X := X) ha (fun _ _ => rfl) H H0 H1 Hg
  have hid : orbitsMap X (ContinuousMap.id E) (fun (g : G) e => rfl) = ContinuousMap.id _ :=
    ContinuousMap.ext fun q => Quot.inductionOn q fun _ => rfl
  rwa [hid] at h

variable (X) in
/-- **Homotopy orbits do not depend on the universal bundle.** -/
theorem nonempty_homotopyEquiv_orbits (hp : IsUniversalPrincipalBundle G p)
    (hp' : IsUniversalPrincipalBundle G p') :
    Nonempty (ContinuousMap.HomotopyEquiv (Quot (DiagonalRel G E X))
      (Quot (DiagonalRel G E' X))) := by
  obtain ⟨a, ha⟩ := exists_equivariantMap hp hp'
  obtain ⟨b, hb⟩ := exists_equivariantMap hp' hp
  have hab : (orbitsMap X b hb).comp (orbitsMap X a ha) =
      orbitsMap X (b.comp a) (fun g e => by simp [ha, hb]) :=
    ContinuousMap.ext fun q => Quot.inductionOn q fun _ => rfl
  have hba : (orbitsMap X a ha).comp (orbitsMap X b hb) =
      orbitsMap X (a.comp b) (fun g e => by simp [ha, hb]) :=
    ContinuousMap.ext fun q => Quot.inductionOn q fun _ => rfl
  exact ⟨⟨orbitsMap X a ha, orbitsMap X b hb, hab ▸ orbitsMap_homotopic_id hp _ _,
    hba ▸ orbitsMap_homotopic_id hp' _ _⟩⟩

end SharedLemmasB
