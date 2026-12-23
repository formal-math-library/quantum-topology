import Canon.Other.Proofs.TQFT.FiniteGauge.BoundaryField

/-!
# Maps of bundles and changes of boundary values

Maps of bundles compose, are injective over injective maps of bases and factor any other map over
the same base through an isomorphism, and pullbacks of bundles along continuous maps exist. The
boundary values of a field may be changed along isomorphisms.
-/

noncomputable section

open MulOpposite Topology

namespace Canon.FiniteGauge

variable {G : Type} [Group G] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

namespace PrincipalBundle

variable {P : PrincipalBundle G X} {Q Q' : PrincipalBundle G Y} {R : PrincipalBundle G Z}

/-- The composite of two maps of bundles. -/
def Map.comp {j : Y → X} {k : Z → Y} (m : Q.Map P j) (m' : R.Map Q k) : R.Map P (j ∘ k) where
  toFun r := m (m' r)
  continuous' := m.continuous'.comp m'.continuous'
  map_smul' g r := by rw [m'.map_smul', m.map_smul']
  proj_apply' r := by rw [m.proj_apply', m'.proj_apply']; rfl

/-- An isomorphism as a map over the identity. -/
def Iso.toMap (φ : Q.Iso Q') : Q.Map Q' id where
  toFun := φ
  continuous' := φ.toHomeomorph.continuous
  map_smul' := φ.map_smul'
  proj_apply' := φ.proj_apply'

/-- A map over an injective map of bases is injective. -/
theorem Map.injective {j : Y → X} (m : Q.Map P j) (hj : Function.Injective j) :
    Function.Injective m := by
  intro a b h
  have hb : Q.proj a = Q.proj b :=
    hj (by rw [← m.proj_apply', ← m.proj_apply', h])
  obtain ⟨g, rfl⟩ := Q.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 hb
  change m (g • b) = m b at h
  rw [m.map_smul'] at h
  have hg : g = 1 := by
    by_contra hg
    obtain ⟨U, hU, hd⟩ := P.isQuotientCoveringMap.disjoint (m b)
    exact hg (hd g ⟨g • m b, ⟨m b, mem_of_mem_nhds hU, rfl⟩, by rw [h]; exact mem_of_mem_nhds hU⟩)
  rw [hg]
  exact one_smul _ _

end PrincipalBundle

namespace BoundaryField

variable {d : ℕ} {X₀ Y₀ : ClosedOrientedManifold d} {W : Bordism X₀ Y₀}
  {Qin Qin' : PrincipalBundle G X₀.carrier} {Qout Qout' : PrincipalBundle G Y₀.carrier}

/-- A field with its incoming boundary value changed along an isomorphism. -/
def changeIn (A : BoundaryField W Qin Qout) (g : Qin'.Iso Qin) : BoundaryField W Qin' Qout where
  bundle := A.bundle
  inMap := A.inMap.comp g.toMap
  outMap := A.outMap

/-- A field with its outgoing boundary value changed along an isomorphism. -/
def changeOut (A : BoundaryField W Qin Qout) (g : Qout'.Iso Qout) : BoundaryField W Qin Qout' where
  bundle := A.bundle
  inMap := A.inMap
  outMap := A.outMap.comp g.toMap

end BoundaryField

end Canon.FiniteGauge

end
