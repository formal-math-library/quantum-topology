import Canon.Bridge.Proofs.KnotPolynomial.RationalTangle
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.Links3.Proofs.Tangle.PlanarCode

/-!
# Closures of tangle diagrams with four ends

The codes `Canon.UnorientedVirtualTangleDiagram` that are planar are exactly those read from a code
`TangleB.PD` of a plane tangle diagram.  For these the denominator closure of the virtual code is
the denominator closure of the plane diagram.
-/

open CombinatorialMapB Sum

namespace Published3.Links.FourEndClosure

variable {a b : ℕ}

/-- The change from the official names of the ends of strands to those of the virtual code. -/
private def rename (T : TangleB.PD a b) :
    T.toRaw.Dart ≃ (PlanarCode.rawCode T.toUnoriented).Dart :=
  T.placeMap.symm.trans (PlanarCode.place T.toUnoriented)

/-- A permutation is carried along a bijection that intertwines it with another one. -/
private theorem permCongr_eq {α β : Type*} {e : α ≃ β} {f : Equiv.Perm α} {g : Equiv.Perm β}
    (h : ∀ x, e (f x) = g (e x)) : e.permCongr f = g :=
  Equiv.ext fun y => (h (e.symm y)).trans (congrArg g (e.apply_symm_apply y))

/-- The change of names carries arcs to arcs. -/
private theorem rename_edge (T : TangleB.PD a b) :
    (rename T).permCongr T.toRaw.edgePerm = (PlanarCode.rawCode T.toUnoriented).edgePerm := by
  refine permCongr_eq fun d => ?_
  have h := PlanarCode.place_edge T.toUnoriented (T.placeMap.symm d)
  refine Eq.trans (congrArg (PlanarCode.place T.toUnoriented) ?_) h
  exact congrArg (fun y => T.placeMap.symm (T.edge y)) (T.placeMap.apply_symm_apply d).symm

/-- The change of names keeps the turns about the crossings and about the outside of the strip. -/
private theorem rename_rot (T : TangleB.PD a b) :
    (rename T).permCongr T.toRaw.rotPerm = (PlanarCode.rawCode T.toUnoriented).rotPerm := by
  refine permCongr_eq fun d => ?_
  rcases d with x | p
  · refine (congrArg (rename T) (T.toRaw.rotPerm_apply_inl x)).trans
      (Eq.trans ?_ ((PlanarCode.rawCode T.toUnoriented).rotPerm_apply_inl _).symm)
    exact congrArg inl (Prod.ext rfl (add_sub_right_comm _ _ _))
  · have hp : ∀ q, rename T (inr q) = inr q := fun q =>
      congrArg inr ((Canon.stripBoundaryEquiv a b).symm_apply_apply q)
    exact (hp _).trans (congrArg (PlanarCode.rawCode T.toUnoriented).rotPerm (hp p)).symm

/-- A code of a plane tangle diagram is read as a planar virtual code. -/
theorem isPlanar_toUnoriented (T : TangleB.PD a b) : T.toUnoriented.IsPlanar := by
  refine (PlanarCode.isPlanar_agreement _).2 ((PlanarCode.rawCode T.toUnoriented).isPlanar_iff.1
    ((TangleB.RawPD.isPlanar_iff_euler _).2 ?_))
  have h := (TangleB.RawPD.isPlanar_iff_euler _).1 T.isPlanar_toRaw
  have hn := numOrbits_image_permCongr (rename T)
  have hm : (rename T).permCongr (T.toRaw.rotPerm * T.toRaw.edgePerm) =
      (PlanarCode.rawCode T.toUnoriented).rotPerm * (PlanarCode.rawCode T.toUnoriented).edgePerm := by
    rw [← rename_edge, ← rename_rot]
    exact Equiv.ext fun x => by simp
  rw [← hn, ← hn, ← hn, ← hn] at h
  rw [Set.image_singleton, Set.image_singleton, Set.image_singleton, Set.image_pair, hm,
    rename_edge, rename_rot] at h
  exact h

/-- **Planar codes.** A virtual code is planar exactly when it is read, up to a renumbering of the
crossings, from a code of a plane tangle diagram. -/
theorem isPlanar_iff_exists_code (U : Canon.UnorientedVirtualTangleDiagram (a + b)) :
    U.IsPlanar ↔ ∃ T : TangleB.PD a b, U.IsIso T.toUnoriented := by
  refine ⟨fun h => ?_, fun ⟨T, hT⟩ => hT.isPlanar_iff.2 (isPlanar_toUnoriented T)⟩
  let T : TangleB.PD a b := (PlanarCode.rawCode U).toPD
    ((PlanarCode.rawCode U).isPlanar_iff.2 ((PlanarCode.isPlanar_agreement U).1 h))
  have hid : ∀ y : (Fin U.numCrossings × Fin 4) ⊕ Fin (a + b),
      Sum.map (fun x => (x.1, x.2 + 0)) id y = y := by
    rintro (⟨c, s⟩ | i)
    · exact congrArg inl (Prod.ext rfl (add_zero s))
    · rfl
  have hplace : ∀ y, T.placeMap y = PlanarCode.place U y := by
    rintro (⟨c, s⟩ | i)
    · exact congrArg inl (Prod.ext rfl (add_zero (s : ZMod 4)))
    · rfl
  refine ⟨T, rfl, Equiv.refl _, fun _ => false, fun x => ?_⟩
  refine (hid _).trans (Eq.trans ?_ (congrArg T.toUnoriented.edge (hid x)).symm)
  refine (T.placeMap.symm_apply_eq.2 ?_).symm
  exact ((congrArg T.edge (hplace x)).trans
    (congrArg (fun y => PlanarCode.place U (U.edge y)) ((PlanarCode.place U).symm_apply_apply x))).trans
      (hplace _).symm

/-- **The denominator closure.** If a virtual code with four ends is that of a plane tangle diagram
`T`, then its denominator closure is the code of the denominator closure of `T`. -/
theorem isIso_denominatorClosure {T : TangleB.PD 2 2} {U : Canon.UnorientedVirtualTangleDiagram 4}
    (hU : U.IsIso T.toUnoriented) :
    U.denominatorClosure.IsIso (Diagram.denominator T).toUnoriented :=
  Diagram.isIso_denominatorClosure_toUnoriented hU

end Published3.Links.FourEndClosure
