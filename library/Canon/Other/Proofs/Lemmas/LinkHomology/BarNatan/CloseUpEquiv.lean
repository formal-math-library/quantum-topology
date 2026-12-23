import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.CloseUp

/-!
# Morphisms are the fillings of their boundary curves

Seeing a cobordism from its boundary curves is a bijection between the cobordisms from `S` to `T`
and those from their curves to nothing, which matches the gluings of every local picture. So it
identifies the morphisms modulo any local relations.

## Main definitions

* `Canon.BarNatan.Cobordism.openDown`: a filling of the curves read between the smoothings;
* `Canon.BarNatan.Cobordism.closeUpEquiv`, `Canon.BarNatan.closeUpLinear`: the bijections.
-/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Canon.BarNatan

open ComponentData Sum

variable {n : ℕ} {S T : Smoothing n}

/-- The labels of a cobordism from the curves to nothing. -/
abbrev CurveAtom (S T : Smoothing n) : Type :=
  Atom (Smoothing.ofCircles (BoundaryCurve S T)) Smoothing.empty

namespace ComponentData

/-- The labels on the curves of a piece over the curves. -/
def openBoundary (q : ComponentData (CurveAtom S T)) : Finset (Atom S T) :=
  Finset.univ.filter fun a => curveLabel a ∈ q.boundary

/-- A piece over the curves read between the smoothings: the arcs on it lose their degree. -/
def openDown (q : ComponentData (CurveAtom S T)) : ComponentData (Atom S T) :=
  ⟨q.openBoundary, q.degree - (⟨q.openBoundary, 0, 0⟩ : ComponentData (Atom S T)).numArcs, q.dots⟩

theorem closeUp_openDown (q : ComponentData (CurveAtom S T)) : q.openDown.closeUp = q := by
  refine ComponentData.ext ?_ ?_ rfl
  · ext a
    show a ∈ q.openBoundary.image curveLabel ↔ _
    simp only [openBoundary, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨b, hb, e⟩ => e ▸ hb, fun ha => ?_⟩
    rcases a with c | c | i
    · obtain ⟨b, hb⟩ := exists_curveLabel_eq c
      exact ⟨b, hb ▸ ha, hb⟩
    · exact c.elim0
    · exact i.elim0
  · show q.degree - (⟨q.openBoundary, 0, 0⟩ : ComponentData (Atom S T)).numArcs +
      ((⟨q.openBoundary, 0, 0⟩ : ComponentData (Atom S T)).numArcs : ℤ) = _
    omega

theorem openBoundary_closed (q : ComponentData (CurveAtom S T)) (i : Fin n)
    (hi : i ∈ walls q.openDown) : S.arc i ∈ walls q.openDown ∧ T.arc i ∈ walls q.openDown := by
  have h : ∀ j, S.arc i = j ∨ T.arc i = j →
      closureUnder S.arc T.arc j = closureUnder S.arc T.arc i := fun j hj => by
    rw [← Cobordism.orbitSet_pair]
    exact orbitSet_eq_iff.2 (.symm _ _ (.rel _ _ (by simpa [Step] using hj)))
  simp only [mem_walls, openDown, openBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
    at hi ⊢
  constructor
  · convert hi using 1
    simp [curveLabel, h _ (.inl rfl)]
  · convert hi using 1
    simp [curveLabel, h _ (.inr rfl)]

/-- A surface over the curves is one between the smoothings. -/
theorem IsSurface.openDown {q : ComponentData (CurveAtom S T)} (hq : q.IsSurface) :
    q.openDown.IsSurface := by
  refine ⟨openBoundary_closed q, ?_⟩
  obtain ⟨g, hg⟩ := (isSurface_zero_iff _).1 hq
  obtain ⟨m, hm⟩ := even_card_walls fun i hi => (openBoundary_closed q i hi).1
  have hb : boundaryCircles q.openDown = q.boundary.card := by
    rw [← IsSurface.card_closeUp, closeUp_openDown]
  let p₀ : ComponentData (Atom S T) :=
    ⟨q.openBoundary, 2 - (boundaryCircles q.openDown : ℤ) - m, 0⟩
  have hw : walls p₀ = walls q.openDown := rfl
  have hp₀ : p₀.IsSurface := ⟨openBoundary_closed q, 0, by
    rw [hw, show boundaryCircles p₀ = boundaryCircles q.openDown from rfl,
      show p₀.degree = 2 - (boundaryCircles q.openDown : ℤ) - m from rfl, hm]
    omega⟩
  have hn := hp₀.two_mul_numArcs
  rw [hw] at hn
  refine ⟨g, ?_⟩
  show 2 * (q.degree - ((⟨q.openBoundary, 0, 0⟩ : ComponentData (Atom S T)).numArcs : ℤ)) + _ = _
  have e : p₀.numArcs = (⟨q.openBoundary, 0, 0⟩ : ComponentData (Atom S T)).numArcs := rfl
  rw [hb]
  omega

end ComponentData

namespace Cobordism

/-- A filling of the curves read as a cobordism between the smoothings. -/
def openDown (g : Cobordism (Smoothing.ofCircles (BoundaryCurve S T)) Smoothing.empty) :
    Cobordism S T where
  components := g.components.map ComponentData.openDown
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter, ← g.countP_eq_one (curveLabel a)]
    exact Multiset.countP_congr rfl fun q _ => propext
        (by simp [ComponentData.openDown, openBoundary])
  isSurface p hp := by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact (g.isSurface q hq).openDown

theorem closeUp_openDown
    (g : Cobordism (Smoothing.ofCircles (BoundaryCurve S T)) Smoothing.empty) :
    g.openDown.closeUp = g := by
  refine Cobordism.ext ?_
  show (g.components.map ComponentData.openDown).map ComponentData.closeUp = g.components
  rw [Multiset.map_map]
  exact (Multiset.map_congr rfl fun q _ => q.closeUp_openDown).trans (Multiset.map_id' _)

/-- Cobordisms are the fillings of their boundary curves. -/
@[simps]
def closeUpEquiv :
    Cobordism S T ≃ Cobordism (Smoothing.ofCircles (BoundaryCurve S T)) Smoothing.empty where
  toFun := closeUp
  invFun := openDown
  left_inv _ := closeUp_injective (closeUp_openDown _)
  right_inv := closeUp_openDown

/-- Every cobordism of the curves into further circles comes from one between the smoothings. -/
theorem closeUpHeld_surjective {C : Type} [Fintype C] [DecidableEq C] :
    Function.Surjective (closeUpHeld (S := S) (T := T) (C := C)) := by
  intro Y
  let e := Equiv.ofBijective _ (heldLabel_bijective (S := S) (T := T) (C := C))
  let g : Cobordism (Smoothing.ofCircles (BoundaryCurve S (T.addCircles C))) Smoothing.empty :=
    { components := Y.components.map (ComponentData.map e.symm)
      countP_eq_one := fun a => by
        rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter, ← Y.countP_eq_one (e a)]
        refine Multiset.countP_congr rfl fun q _ => propext ?_
        simp only [map_boundary, Finset.mem_image]
        refine ⟨?_, fun h => ⟨e a, h, e.symm_apply_apply a⟩⟩
        rintro ⟨b, hb, rfl⟩
        rwa [e.apply_symm_apply]
      isSurface := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
        obtain ⟨γ, hγ⟩ := p.isSurface_zero_iff.1 (Y.isSurface p hp)
        refine (ComponentData.isSurface_zero_iff _).2 ⟨γ, ?_⟩
        rw [map_degree, map_boundary, Finset.card_image_of_injective _ e.symm.injective]
        exact hγ }
  refine ⟨g.openDown, Cobordism.ext ?_⟩
  show g.openDown.closeUp.components.map (ComponentData.map heldLabel) = Y.components
  rw [closeUp_openDown, Multiset.map_map]
  refine (Multiset.map_congr rfl fun q _ => ?_).trans (Multiset.map_id' _)
  rw [Function.comp_apply, ComponentData.map_map,
    show heldLabel ∘ ⇑e.symm = id from funext e.apply_symm_apply]
  exact ComponentData.ext Finset.image_id rfl rfl

end Cobordism

variable {k : Type*} [CommRing k] (R : Set (LocalPicture k)) (S T)

/-- The gluings of the relations between smoothings are those over their curves. -/
theorem localSubmodule_map_closeUp :
    (localSubmodule R S T).map (Finsupp.lmapDomain k k Cobordism.closeUp) =
      localSubmodule R (Smoothing.ofCircles (BoundaryCurve S T)) Smoothing.empty := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 localSubmodule_le_comap_closeUp)
    (Submodule.span_le.2 ?_)
  rintro _ ⟨r, hr, Y, rfl⟩
  obtain ⟨X, rfl⟩ := Cobordism.closeUpHeld_surjective Y
  refine ⟨glueLocal X r.2, glueLocal_mem hr X, ?_⟩
  rw [Finsupp.lmapDomain_apply, glueLocal, glueLocal, ← Finsupp.mapDomain_comp]
  exact congrArg (fun φ => r.2.mapDomain φ) (funext X.closeUp_comp_sideBySide)

/-- Morphisms modulo local relations seen from the boundary curves. -/
def closeUpLinear :
    LocalHom R S T ≃ₗ[k] LocalHom R (Smoothing.ofCircles (BoundaryCurve S T)) Smoothing.empty :=
  Submodule.Quotient.equiv _ _ (Finsupp.domLCongr Cobordism.closeUpEquiv) (by
    rw [← localSubmodule_map_closeUp S T R]
    refine congrArg (fun φ => (localSubmodule R S T).map φ) (LinearMap.ext fun x => ?_)
    exact Finsupp.equivMapDomain_eq_mapDomain _ _)

@[simp]
theorem closeUpLinear_localClass (f : Cobordism S T) :
    closeUpLinear S T R (localClass R f) = localClass R f.closeUp := by
  simp [closeUpLinear, localClass, Submodule.Quotient.equiv]

end Canon.BarNatan

end
