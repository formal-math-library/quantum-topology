/-
A signed homeomorphism of two pieces from an isomorphism of groups around them.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceHomeomorphism

/-!
# Matched pieces in the groups of the manifolds

Two pieces mapped injectively on fundamental groups into two spaces are related by a signed
homeomorphism when an isomorphism of the groups of the spaces carries the group of the first piece
to a conjugate of that of the second and, in it, the groups of the classes of the first to those
of the second by conjugators from that piece, keeping the colours and multiplying the pairings by
the sign.

## Main results

* `LowDimensionalTopology.signedHomeo_of_mulEquiv_ambient`.
-/

open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open NormalSurfaces (tetraList)

noncomputable section

namespace LowDimensionalTopology

variable {A X M : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace M]

/-- Loops read through two maps are read through each along its path. -/
theorem pathHom_comp (f : C(X, M)) (g : C(A, X)) (z : A) {a : X} {x₀ : M} (η : Path x₀ (f a))
    (γ : Path a (g z)) (p : FundamentalGroup A z) :
    pathHom (f.comp g) z (η.trans (γ.map f.continuous)) p =
      pathHom f a η (pathHom g z γ p) := by
  simp only [pathHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [MulEquiv.symm_apply_eq, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    MulEquiv.apply_symm_apply, ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    MulEquiv.apply_symm_apply]
  exact FundamentalGroup.map_comp_apply f g z p

/-- Reading along a loop followed by a path conjugates by the class of the loop. -/
theorem pathHom_trans_loop (f : C(A, M)) (z : A) {x₀ : M} (l : Path x₀ x₀)
    (γ : Path x₀ (f z)) (p : FundamentalGroup A z) :
    pathHom f z (l.trans γ) p =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))⁻¹ * pathHom f z γ p *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) := by
  set c := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) with hc
  have key : ∀ u, fundamentalGroupMulEquivOfPath (l.trans γ) (c⁻¹ * u * c) =
      fundamentalGroupMulEquivOfPath γ u := fun u => by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, ← hc, MulAut.conj_apply]
    group
  simp only [pathHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [MulEquiv.symm_apply_eq, key, MulEquiv.apply_symm_apply]

/-- **An isomorphism of the groups around two pieces that matches them, their classes, colours
and pairings gives a signed homeomorphism.** -/
theorem signedHomeo_of_mulEquiv_ambient {N : Type} [TopologicalSpace N] {x y : PieceInput}
    (hx : IsPiece x) (hy : IsPiece y) {k : ℕ} [NeZero k] {v v' : Fin k → ℕ}
    (hv : ∀ j, SameMember x.sides (v j) (v j)) (hv' : ∀ j, SameMember y.sides (v' j) (v' j))
    (hall : ∀ w, SameMember x.sides w w → ∃! j, ∃ l, isWalk x.sides (v j) w l)
    (hall' : ∀ w, SameMember y.sides w w → ∃! j, ∃ l, isWalk y.sides (v' j) w l)
    {x₀ : M} {y₀ : N} (f : C(x.space, M)) (f' : C(y.space, N)) {a : x.space} {b : y.space}
    (η : Path x₀ (f a)) (η' : Path y₀ (f' b)) (hinj : Function.Injective (pathHom f a η))
    (hinj' : Function.Injective (pathHom f' b η'))
    (φ : FundamentalGroup M x₀ ≃* FundamentalGroup N y₀) (g : FundamentalGroup N y₀)
    (hpiece : (pathHom f a η).range.map φ.toMonoidHom =
      (pathHom f' b η').range.map (MulAut.conj g).toMonoidHom)
    (z : ∀ j, classSpace x.1.1 (sideList x.1) (v j))
    (z' : ∀ j, classSpace y.1.1 (sideList y.1) (v' j))
    (γ : ∀ j, Path a (x.classToSpace (v j) (z j)))
    (γ' : ∀ j, Path b (y.classToSpace (v' j) (z' j)))
    (s : Fin k → FundamentalGroup N y₀) (hs : ∀ j, s j ∈ (pathHom f' b η').range)
    (hclass : ∀ j, (pathHom (f.comp (x.classToSpace (v j))) (z j)
        (η.trans ((γ j).map f.continuous))).range.map φ.toMonoidHom =
      (pathHom (f'.comp (y.classToSpace (v' j))) (z' j)
        (η'.trans ((γ' j).map f'.continuous))).range.map (MulAut.conj (g * s j)).toMonoidHom)
    (q : ∀ j p, Path (z j) p) (q' : ∀ j p, Path (z' j) p) {e : Bool}
    (hcol : ∀ j, x.2.2.getD (v j) 0 = y.2.2.getD (v' j) 0)
    (hform : ∀ j (Ψ : FundamentalGroup _ (z j) →* FundamentalGroup _ (z' j)),
      (∀ p, pathHom (f'.comp (y.classToSpace (v' j))) (z' j)
          (η'.trans ((γ' j).map f'.continuous)) (Ψ p) =
        (g * s j)⁻¹ * φ (pathHom (f.comp (x.classToSpace (v j))) (z j)
          (η.trans ((γ j).map f.continuous)) p) * (g * s j)) → ∀ c c',
      cupPairing (tetraList x.1) x.2.1 (sideList x.1) (classLabel (q j)) (c.comp Ψ) (c'.comp Ψ) =
        signOf e * cupPairing (tetraList y.1) y.2.1 (sideList y.1) (classLabel (q' j)) c c') :
    SignedHomeo x y e := by
  set F := pathHom f a η
  set F' := pathHom f' b η'
  let χ := φ.trans (MulAut.conj g⁻¹)
  have hχ : ∀ u, χ u = g⁻¹ * φ u * g := fun u => by simp [χ]
  have hrange : F.range.map χ.toMonoidHom = F'.range := by
    ext u
    have h := SetLike.ext_iff.1 hpiece (g * u * g⁻¹)
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at h
    rw [Subgroup.mem_map_equiv,
      show χ.symm u = φ.symm (g * u * g⁻¹) from χ.symm_apply_eq.2 (by
        rw [hχ, φ.apply_symm_apply]; group)]
    rw [show g⁻¹ * (g * u * g⁻¹) * g = u by group] at h
    exact h
  let ψ : FundamentalGroup x.space a ≃* FundamentalGroup y.space b :=
    (MonoidHom.ofInjective hinj).trans
      ((F.range.equivMapOfInjective χ.toMonoidHom χ.injective).trans
        ((MulEquiv.subgroupCongr hrange).trans (MonoidHom.ofInjective hinj').symm))
  have hψ : ∀ u, F' (ψ u) = g⁻¹ * φ (F u) * g := fun u =>
    (MonoidHom.apply_ofInjective_symm hinj' _).trans (hχ (F u))
  choose w hw using hs
  choose l hl using fun j => Path.Homotopic.Quotient.mk_surjective
    (FundamentalGroup.toPath (w j)⁻¹)
  -- the classes of the second piece, read along the corrected paths
  have hread : ∀ j p, F' (pathHom (y.classToSpace (v' j)) (z' j) ((l j).trans (γ' j)) p) =
      s j * pathHom (f'.comp (y.classToSpace (v' j))) (z' j)
        (η'.trans ((γ' j).map f'.continuous)) p * (s j)⁻¹ := fun j p => by
    have hwl : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l j)) = (w j)⁻¹ := hl j
    rw [pathHom_trans_loop, hwl, inv_inv, map_mul, map_mul, map_inv, hw j, ← pathHom_comp]
  have hread₀ : ∀ j p, F (pathHom (x.classToSpace (v j)) (z j) (γ j) p) =
      pathHom (f.comp (x.classToSpace (v j))) (z j) (η.trans ((γ j).map f.continuous)) p :=
    fun j p => (pathHom_comp _ _ _ _ _ _).symm
  refine signedHomeo_of_mulEquiv hx hy hv hv' hall hall' ψ z z' γ (fun j => (l j).trans (γ' j))
    (fun j => ?_) q q' hcol fun j Ψ hΨ => hform j Ψ fun p => ?_
  · refine Subgroup.map_injective hinj' ?_
    ext u
    have h := SetLike.ext_iff.1 (hclass j) (g * u * g⁻¹)
    simp only [Subgroup.mem_map, MonoidHom.mem_range, exists_exists_eq_and,
      MulEquiv.coe_toMonoidHom, hψ, hread₀, hread, MulAut.conj_apply] at h ⊢
    refine (exists_congr fun p => ?_).trans (h.trans (exists_congr fun p => ?_))
    · exact ⟨fun e => by rw [← e]; group, fun e => by rw [e]; group⟩
    · exact ⟨fun e => by rw [show u = g⁻¹ * (g * u * g⁻¹) * g by group, ← e]; group,
        fun e => by rw [← e]; group⟩
  · have h1 := congrArg F' (hΨ p)
    rw [hread, hψ, hread₀] at h1
    rw [show pathHom (f'.comp (y.classToSpace (v' j))) (z' j)
        (η'.trans ((γ' j).map f'.continuous)) (Ψ p) = (s j)⁻¹ * (s j * pathHom
          (f'.comp (y.classToSpace (v' j))) (z' j) (η'.trans ((γ' j).map f'.continuous)) (Ψ p) *
            (s j)⁻¹) * s j by group, h1]
    group

end LowDimensionalTopology

end
