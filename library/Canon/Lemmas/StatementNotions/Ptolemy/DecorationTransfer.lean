/-
Decorated representations carried between the complement of the vertices and a space under it.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Ptolemy.Decoration

/-!
# Transfer of decorated representations

A map `ι` of the complement of the vertices into a space `Y`, with a path to a base point, pulls
a decorated representation for `ι` back to one for the identity of the complement, keeping the
cosets, so genericity and coordinates. If `ι` is bijective on classes of paths the transfer has
an inverse, which pushes a decoration on the complement forward to `Y`.

## Main definitions

* `Ptolemy.DecoratedRepresentation.pullback`: the decoration on the complement of the vertices.
* `Ptolemy.DecoratedRepresentation.pushforward`: the decoration in `Y`.
-/

noncomputable section

open Matrix

universe u v

namespace Ptolemy

/-- The image of a composite of classes of paths is the composite of the images. -/
theorem quotient_map_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b c : X}
    (f : C(X, Y)) (P : Path.Homotopic.Quotient a b) (Q : Path.Homotopic.Quotient b c) :
    (P.trans Q).map f = (P.map f).trans (Q.map f) := by
  induction P using Path.Homotopic.Quotient.ind with | mk P => ?_
  induction Q using Path.Homotopic.Quotient.ind with | mk Q => ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans P Q f.continuous)

end Ptolemy

namespace Ptolemy.DecoratedRepresentation

open Path.Homotopic.Quotient

variable {Y : Type u} [TopologicalSpace Y] {τ : Type v} {g : TetrahedralGluing τ}
  {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y} {n : ℕ} {z₀ : ↥(g.idealVerticesᶜ)}
  (γ : Path (ι z₀) y₀)

/-- A decorated representation for `ι` pulled back to the identity of the complement of the
vertices along a path from the image of the new base point to the old one: the loops are carried
by `ι` and the path, and a lifted tetrahedron keeps its cosets. -/
def pullback (d : DecoratedRepresentation g ι y₀ n) :
    DecoratedRepresentation g (ContinuousMap.id _) z₀ n where
  rep := d.rep.comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp
    (FundamentalGroup.map ι z₀))
  coset t ξ i := d.coset t ((Path.Homotopic.Quotient.mk γ.symm).trans (ξ.map ι)) i
  coset_crossing f ξ i hi := by
    have e : (Path.Homotopic.Quotient.mk γ.symm).trans ((ξ.trans ⟦(g.crossing f).map
        (ContinuousMap.id ↥(g.idealVerticesᶜ)).continuous⟧).map ι) =
        ((Path.Homotopic.Quotient.mk γ.symm).trans (ξ.map ι)).trans
          ⟦(g.crossing f).map ι.continuous⟧ :=
      (congrArg _ (quotient_map_trans ι ξ _)).trans (trans_assoc _ _ _).symm
    exact (congrArg (d.coset _ · _) e).trans (d.coset_crossing f _ i hi)
  coset_equivariant p t ξ i := by
    set q := FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map ι z₀ p)
      with hq
    have e : (Path.Homotopic.Quotient.mk γ.symm).trans
          (((FundamentalGroup.toPath p⁻¹).trans ξ).map ι) =
        (FundamentalGroup.toPath q⁻¹).trans
          ((Path.Homotopic.Quotient.mk γ.symm).trans (ξ.map ι)) := by
      rw [hq, ← map_inv, ← map_inv, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
        quotient_map_trans]
      show _ = ((Path.Homotopic.Quotient.mk γ.symm).trans
          (((FundamentalGroup.toPath p⁻¹).map ι).trans (Path.Homotopic.Quotient.mk γ))).trans
        ((Path.Homotopic.Quotient.mk γ.symm).trans (ξ.map ι))
      simp [trans_assoc,
        ← trans_assoc (Path.Homotopic.Quotient.mk γ) (Path.Homotopic.Quotient.mk γ).symm]
    exact (congrArg (d.coset t · i) e).trans (d.coset_equivariant q t _ i)

theorem IsGeneric.pullback {d : DecoratedRepresentation g ι y₀ n} (hd : d.IsGeneric) :
    (d.pullback γ).IsGeneric :=
  fun t ξ => hd t ((Path.Homotopic.Quotient.mk γ.symm).trans (ξ.map ι))

theorem HasCoordinates.pullback {d : DecoratedRepresentation g ι y₀ n} {c : τ → Index n → ℂ}
    (hd : d.HasCoordinates c) : (d.pullback γ).HasCoordinates c :=
  fun t ξ => hd t ((Path.Homotopic.Quotient.mk γ.symm).trans (ξ.map ι))

variable (hι : ∀ x y, Function.Bijective fun η : Path.Homotopic.Quotient x y => η.map ι)

/-- The class of paths of the complement of the vertices over a class in `Y`. -/
def liftClass {x : ↥(g.idealVerticesᶜ)} (η : Path.Homotopic.Quotient y₀ (ι x)) :
    Path.Homotopic.Quotient z₀ x :=
  ((hι z₀ x).2 ((Path.Homotopic.Quotient.mk γ).trans η)).choose

theorem map_liftClass {x : ↥(g.idealVerticesᶜ)} (η : Path.Homotopic.Quotient y₀ (ι x)) :
    (liftClass γ hι η).map ι = (Path.Homotopic.Quotient.mk γ).trans η :=
  ((hι z₀ x).2 ((Path.Homotopic.Quotient.mk γ).trans η)).choose_spec

include hι in
theorem bijective_fundamentalGroup_map :
    Function.Bijective (FundamentalGroup.map ι z₀) := hι z₀ z₀

/-- The loop of the complement of the vertices over a loop of `Y`. -/
def liftLoop : FundamentalGroup Y y₀ →* FundamentalGroup ↥(g.idealVerticesᶜ) z₀ :=
  (MulEquiv.ofBijective (FundamentalGroup.map ι z₀)
      (bijective_fundamentalGroup_map hι)).symm.toMonoidHom.comp
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom

theorem equiv_map_liftLoop (p : FundamentalGroup Y y₀) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (FundamentalGroup.map ι z₀ (liftLoop γ hι p)) = p :=
  (congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath γ)
    ((MulEquiv.ofBijective (FundamentalGroup.map ι z₀)
      (bijective_fundamentalGroup_map hι)).apply_symm_apply _)).trans
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).apply_symm_apply p)

/-- A decorated representation for the identity of the complement of the vertices pushed forward
by a map that is bijective on classes of paths. -/
def pushforward (d : DecoratedRepresentation g (ContinuousMap.id _) z₀ n) :
    DecoratedRepresentation g ι y₀ n where
  rep := d.rep.comp (liftLoop γ hι)
  coset t η i := d.coset t (liftClass γ hι η) i
  coset_crossing f η i hi := by
    have e : liftClass γ hι (η.trans ⟦(g.crossing f).map ι.continuous⟧) =
        (liftClass γ hι η).trans
          ⟦(g.crossing f).map (ContinuousMap.id ↥(g.idealVerticesᶜ)).continuous⟧ := by
      refine (hι _ _).1 ?_
      refine (map_liftClass γ hι _).trans ((trans_assoc _ _ _).symm.trans ?_)
      refine (congrArg (fun v => Path.Homotopic.Quotient.trans v _)
        (map_liftClass γ hι η).symm).trans ?_
      exact (quotient_map_trans ι (liftClass γ hι η)
        (Path.Homotopic.Quotient.mk (g.crossing f))).symm
    exact (congrArg (d.coset _ · _) e).trans (d.coset_crossing f _ i hi)
  coset_equivariant p t η i := by
    have e : liftClass γ hι ((FundamentalGroup.toPath p⁻¹).trans η) =
        (FundamentalGroup.toPath (liftLoop γ hι p)⁻¹).trans (liftClass γ hι η) :=
      (hι _ _).1 (by
        show (liftClass γ hι _).map ι = Path.Homotopic.Quotient.map _ ι
        rw [map_liftClass, quotient_map_trans, map_liftClass, ← map_inv (liftLoop γ hι)]
        have h := equiv_map_liftLoop γ hι p⁻¹
        rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply] at h
        replace h : (Path.Homotopic.Quotient.mk γ.symm).trans
            (((FundamentalGroup.toPath (liftLoop γ hι p⁻¹)).map ι).trans
              (Path.Homotopic.Quotient.mk γ)) =
              FundamentalGroup.toPath p⁻¹ := h
        rw [← h]
        simp [trans_assoc,
        ← trans_assoc (Path.Homotopic.Quotient.mk γ) (Path.Homotopic.Quotient.mk γ).symm])
    exact (congrArg (d.coset t · i) e).trans (d.coset_equivariant (liftLoop γ hι p) t _ i)

theorem pushforward_rep (d : DecoratedRepresentation g (ContinuousMap.id _) z₀ n)
    (p : FundamentalGroup _ z₀) :
    (d.pushforward γ hι).rep
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map ι z₀ p)) =
        d.rep p := by
  refine congrArg d.rep ((hι z₀ z₀).1
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).injective ?_))
  exact equiv_map_liftLoop γ hι _

theorem IsGeneric.pushforward {d : DecoratedRepresentation g (ContinuousMap.id _) z₀ n}
    (hd : d.IsGeneric) : (d.pushforward γ hι).IsGeneric :=
  fun t η => hd t (liftClass γ hι η)

theorem HasCoordinates.pushforward {d : DecoratedRepresentation g (ContinuousMap.id _) z₀ n}
    {c : τ → Index n → ℂ} (hd : d.HasCoordinates c) :
    (d.pushforward γ hι).HasCoordinates c :=
  fun t η => hd t (liftClass γ hι η)

end Ptolemy.DecoratedRepresentation

end
