/-
Chains of fillings of drilled manifolds.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricCentre
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.DrillFilling

/-!
# Filling all drilled circles

A manifold with torus ends is reached from the complement of the cores of disjoint solid tori by
filling their ends one after another, with decorations found backwards from those of the
manifold.  With centres these exist on connected pieces, as filling is onto on homology.

## Main results

* `SeibergWitten.TorsionSide.exists_fillPath_drilling`: the chain, its map and its cores.
* `SeibergWitten.TorsionSide.Comparison.centred_restricts`: centres are found backwards.
-/

open Set SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

/-- A filling is standard when the filled end is read in the polar coordinates around the core
of its solid torus. -/
def TorusFilling.IsStandard {E M : TorusManifold} (f : TorusFilling E M) : Prop :=
  ∀ p, f.incl (E.torusEnd f.slot p) = f.solidTorus (coreCoordinates p)

/-- Filling a drilled circle is standard. -/
theorem Drilling.isStandard_filling {M E E' : TorusManifold} {n : ℕ} {T : TorusTubes M (n + 1)}
    (d : Drilling T E) (d' : Drilling T.tail E') : (d.filling d').IsStandard := fun p => by
  refine d'.isOpenEmbedding_incl.injective ?_
  show d'.incl (d.step d' (E.torusEnd (d.endEquiv (Sum.inl 0)) p)) =
    d'.incl (d'.firstTube (coreCoordinates p))
  rw [d.incl_step d', d'.incl_firstTube, d.incl_torusEnd]
  rfl

namespace Comparison

/-- A manifold with a decoration, as a piece of the system. -/
def piece (K : Comparison) (E : TorusManifold) (b : K.Base E) : (geometricSystem K).Piece :=
  ⟨E, b⟩

/-- Decorations are found backwards along standard fillings of connected pieces. -/
def Restricts (K : Comparison) : Prop :=
  ∀ {E E' : TorusManifold} [PathConnectedSpace E.carrier] (f : TorusFilling E E'),
    f.IsStandard → ∀ b : K.Base E',
      ∃ (b₀ : K.Base E) (s : E'.H) (σ : ℤˣ), K.IsFillComparison b₀ b f s σ

/-- Centres are found backwards, as filling is onto on homology. -/
theorem centred_restricts {K : Comparison} (hK : K.Restricts) : K.centred.Restricts := by
  intro E E' _ f hf b
  obtain ⟨b₀, s, σ, h⟩ := hK f hf b.1
  obtain ⟨x, hx⟩ := f.surjective_inclH (b.2 - 2 • s - f.core)
  exact ⟨(b₀, x), s, σ, h, by rw [hx]; abel⟩

end Comparison

private theorem mapH_id (M : TorusManifold) :
    TorusManifold.mapH (ContinuousMap.id M.carrier) = AddMonoidHom.id M.H := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨c, rfl⟩ := M.surjective_classMap x
  rw [TorusManifold.mapH_classMap, integralH1.map_id]
  rfl

/-- A filling followed by a chain, with its map and cores. -/
private theorem exists_cons {K : Comparison} {M E E' : TorusManifold} {n : ℕ}
    {T : TorusTubes M (n + 1)} (d : Drilling T E) (d' : Drilling T.tail E')
    {b₀ : K.Base E} {b₁ : K.Base E'} {b : K.Base M} {s : E'.H} {σ : ℤˣ}
    (h : K.IsFillComparison b₀ b₁ (d.filling d') s σ)
    (p : FillPath (geometricSystem K) (K.piece E' b₁) (K.piece M b))
    (hincl : p.incl = TorusManifold.mapH d'.incl)
    (hcores : p.cores = List.ofFn fun i => TorusManifold.coreClass (T.tail.tube i)) :
    ∃ q : FillPath (geometricSystem K) (K.piece E b₀) (K.piece M b),
      q.incl = TorusManifold.mapH d.incl ∧
      q.cores = List.ofFn fun i => TorusManifold.coreClass (T.tube i) := by
  let g : (geometricSystem K).Filling (K.piece E b₀) (K.piece E' b₁) := ⟨d.filling d', s, σ, h⟩
  refine ⟨FillPath.cons g p, ?_, ?_⟩
  · show p.incl.comp (d.filling d').inclH = _
    rw [hincl]
    exact d.mapH_comp_filling d'
  · show p.incl (d.filling d').core :: p.cores = _
    rw [hincl, hcores, List.ofFn_succ]
    exact congrArg₂ _ (d.mapH_core_filling d') rfl

/-- **Filling all drilled circles**: a chain of fillings from a connected drilled piece to the
manifold, whose map is the inclusion and whose cores are those of the tubes. -/
theorem exists_fillPath_drilling (K : Comparison) (hK : K.Restricts) {M : TorusManifold}
    (b : K.Base M) {n : ℕ} (T : TorusTubes M (n + 1)) {E : TorusManifold}
    [PathConnectedSpace E.carrier] (d : Drilling T E) :
    ∃ (b₀ : K.Base E) (p : FillPath (geometricSystem K) (K.piece E b₀) (K.piece M b)),
      p.incl = TorusManifold.mapH d.incl ∧
      p.cores = List.ofFn fun i => TorusManifold.coreClass (T.tube i) := by
  induction n generalizing E with
  | zero =>
    obtain ⟨b₀, s, σ, h⟩ := hK (d.filling (Drilling.refl T.tail)) (d.isStandard_filling _) b
    exact ⟨b₀, exists_cons d (Drilling.refl T.tail) h (FillPath.refl _) (mapH_id M).symm
      List.ofFn_zero.symm⟩
  | succ n ih =>
    have := (d.filling (Drilling.drill T.tail)).pathConnectedSpace
    obtain ⟨b₁, p, hincl, hcores⟩ := ih T.tail (Drilling.drill T.tail)
    obtain ⟨b₀, s, σ, h⟩ := hK (d.filling (Drilling.drill T.tail)) (d.isStandard_filling _) b₁
    exact ⟨b₀, exists_cons d (Drilling.drill T.tail) h p hincl hcores⟩

end SeibergWitten.TorsionSide

end
