/-
Drilling along solid tori and along framed links.
-/
import Canon.Lemmas.Links3.Manifold3.DrillingEmbedding
import Canon.Lemmas.Links3.Proofs.Manifold3.TorusTubes

/-!
# Drilling along solid tori

Disjoint open solid tori away from the ends of a manifold are a framed link in it
(`Published3.Links.TorusTubes.framedLinkEquiv`).  The union of their cores is the link, and the
drilled manifolds agree.  The official one has its ends from a height on above which the solid tori
do not reach, so the ends differ by a change of the height.

A drilling in the sense of the proofs matches the ends at every height.  The drillings along the
solid tori are the official drillings along the framed link that do so; there are always others if
there are ends at all.

## Main definitions

* `Published3.Links.TorusDrilling.MatchesEnds`: an official drilling matches the ends at every
  height.
* `Published3.Links.TorusDrilling.drillingEquiv`: drillings.

## Main results

* `Published3.Links.TorusDrilling.carrier_framedLinkEquiv`: the union of the cores.
* `Published3.Links.TorusDrilling.exists_not_matchesEnds`: official drillings of another kind.
* `Published3.Links.TorusDrilling.exists_diffeomorph_drill`: the drilled manifold.
-/

open Filter Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.TorusDrilling

open SeibergWitten.TorsionSide TorusTubes

variable {M : TorusManifold} {n : ℕ}

/-- **The union of the cores** of the solid tori is the image of the link. -/
theorem carrier_framedLinkEquiv (T : TorusTubes M n) :
    (framedLinkEquiv M n T).1.link.carrier = T.coreSet := by
  refine iUnion_congr fun i => ext fun x => ?_
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(Circle.exp a, 0), rfl, (framedLinkEquiv M n T).1.tube.core i a⟩
  · rintro ⟨⟨u, w⟩, hw, rfl⟩
    obtain rfl : w = 0 := hw
    obtain ⟨a, rfl⟩ := Circle.exp_surjective u
    exact ⟨a, ((framedLinkEquiv M n T).1.tube.core i a).symm⟩

/-- The ends of the two complements are parametrised in the same way. -/
theorem endMap_framedLinkEquiv (T : TorusTubes M n) :
    ∀ (x : Fin n ⊕ Fin M.numEnds) (p : Torus × ℝ),
      (framedLinkEquiv M n T).1.endMap x p = T.endMap x p
  | .inl i, p => congrArg (fun z => T.tube i (z, Real.exp (-p.2) • (p.1.2 : ℂ)))
      (Circle.exp_arg p.1.1)
  | .inr _, _ => rfl

section Official

variable {ι κ : Type*} {N : TorusEndedManifold ι} {F : N.FramedLink n} {E : TorusEndedManifold κ}

/-- The drilling `D` takes every point of an end of `E` to the point of the complement with the same
coordinates, the height included. -/
def MatchesEnds (D : TorusEndedManifold.Drilling F E) : Prop :=
  ∀ x p, F.incl (D.toFun (E.torusEnd (D.endEquiv x) p)) = F.endMap x p

/-- Two drillings with the same map and the same matching of the ends are equal. -/
theorem drilling_ext {D D' : TorusEndedManifold.Drilling F E} (h : ∀ y, D.toFun y = D'.toFun y)
    (he : D.endEquiv = D'.endEquiv) : D = D' := by
  obtain ⟨φ, _, e, _⟩ := D
  obtain ⟨φ', _, e', _⟩ := D'
  obtain rfl : φ = φ' := Diffeomorph.ext h
  obtain rfl : e = e' := he
  rfl

/-- The complement of a framed link is drilled by the identity, which does not match the ends at
every height: the official complement has its ends above the solid tori. -/
theorem exists_not_matchesEnds (F : N.FramedLink n) (x : Fin n ⊕ ι) :
    ∃ D : TorusEndedManifold.Drilling F F.drill, ¬MatchesEnds D := by
  refine ⟨{ Diffeomorph.refl (𝓡 3) F.drill.carrier ∞ with
    preserves := Manifold.Orientation.Preserves.id _
    endEquiv := Equiv.refl _
    exists_apply_torusEnd := fun _ => ⟨id, tendsto_id, .of_forall fun _ _ => rfl⟩ }, fun h => ?_⟩
  have h1 := congrArg Prod.snd (F.endMap_injective x x _ _ (TorusEndedManifold.lt_raise _ _)
    (lt_add_one F.height) (h x ((1, 1), F.height + 1))).2
  exact (Real.one_lt_exp_iff.2 (F.height_nonneg.trans_lt (lt_add_one _))).ne'
    (add_left_cancel h1)

end Official

/-- **Drillings** along the solid tori are the official drillings along the framed link that match
the ends at every height. -/
def drillingEquiv (T : TorusTubes M n) (E : TorusManifold) :
    SeibergWitten.TorsionSide.Drilling T E ≃
      {D : TorusEndedManifold.Drilling (framedLinkEquiv M n T).1 (TorusEnds.equiv E).2 //
        MatchesEnds D} where
  toFun D := ⟨.ofEmbedding D.incl D.isOpenEmbedding_incl.injective D.isLocalDiffeomorph_incl
    D.preserves_incl (by rw [carrier_framedLinkEquiv]; exact D.range_incl) D.endEquiv
    fun x => ⟨id, tendsto_id, .of_forall fun _ _ =>
      (D.incl_torusEnd x _).trans (endMap_framedLinkEquiv T x _).symm⟩,
    fun x p => (D.incl_torusEnd x p).trans (endMap_framedLinkEquiv T x p).symm⟩
  invFun D :=
    have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun y =>
        (framedLinkEquiv M n T).1.incl (D.1.toFun y) :=
      (framedLinkEquiv M n T).1.isLocalDiffeomorph_incl.comp' D.1.toDiffeomorph.isLocalDiffeomorph
    { incl := ⟨fun y => (framedLinkEquiv M n T).1.incl (D.1.toFun y), hl.contMDiff.continuous⟩
      isOpenEmbedding_incl :=
        (framedLinkEquiv M n T).1.link.complement.2.isOpenEmbedding_subtypeVal.comp
          D.1.toHomeomorph.isOpenEmbedding
      isLocalDiffeomorph_incl := hl
      preserves_incl := (framedLinkEquiv M n T).1.preserves_incl.comp D.1.preserves
        ((framedLinkEquiv M n T).1.isLocalDiffeomorph_incl.mdifferentiable (by simp))
        (D.1.toDiffeomorph.mdifferentiable (by simp))
      range_incl := by
        rw [← carrier_framedLinkEquiv]
        exact (D.1.toEquiv.surjective.range_comp _).trans Subtype.range_val
      endEquiv := D.1.endEquiv
      incl_torusEnd := fun x p => (D.2 x p).trans (endMap_framedLinkEquiv T x p) }
  left_inv _ := rfl
  right_inv _ := Subtype.ext (drilling_ext (fun _ => rfl) rfl)

/-- **The drilled manifold**: the complements of the cores and of the framed link are the same
manifold, with the same orientation.  The ends of the official one are the parts of the others above
the height `F.height`. -/
theorem exists_diffeomorph_drill (T : TorusTubes M n) :
    ∃ φ : T.drill.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (framedLinkEquiv M n T).1.drill.carrier,
      T.drill.orientation.Preserves (framedLinkEquiv M n T).1.drill.orientation φ ∧
        ∀ x p, φ (T.drill.torusEnd (finSumFinEquiv x)
            (TorusEndedManifold.raise (framedLinkEquiv M n T).1.height p)) =
          (framedLinkEquiv M n T).1.drill.torusEnd x p :=
  let D := drillingEquiv T _ (.drill T)
  ⟨D.1.toDiffeomorph, D.1.preserves, fun x _ => Subtype.ext (D.2 x _)⟩

end Published3.Links.TorusDrilling
