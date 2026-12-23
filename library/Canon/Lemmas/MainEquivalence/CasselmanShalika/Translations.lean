import Canon.Lemmas.MainEquivalence.CasselmanShalika.LoopFamily
import Canon.Lemmas.MainEquivalence.Kernels.FramedProducts
import Canon.Lemmas.MainEquivalence.Kernels.Products

/-!
# Translations of points of the affine Grassmannian

A family of loops over `Z` moves the points of `Gr ^ n × Z`.  The chains of loops that belong to
these points do not change, since loops change the frame off the point.  Translation is a bijection
of the points over each point of `Z`, so translations of `n` and of some of `n` points form strict
pullbacks.

## Main definitions and results

* `SatakeTheory.OneLabel.mapTimes`, `SatakeTheory.OneLabel.isPullback_mapTimes`: products of a prestack
  with a map.
* `SatakeTheory.OneLabel.LoopFamily.isPullback_translate`: translations are bijections.
* `SatakeTheory.OneLabel.LoopFamily.toTranslate`: chains of loops do not see translations.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence
open DerivedGeometry hiding pointsMap

namespace SatakeTheory.OneLabel

section Products

variable {k : Type u} [CommRing k] {A B : ClassicalPrestack k}

/-- The product of a prestack with a map of prestacks. -/
@[reducible] def mapTimes (Z : ClassicalPrestack k) (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) :
    (Z.prod A).toBasedCategory ⥤ᵇ (Z.prod B).toBasedCategory :=
  prodLift (prodFst Z A) ((prodSnd Z A).comp F)

/-- Maps of products that are bijections over each point of `Z` are base changes of each other. -/
theorem isPullback_mapTimes {Z : ClassicalPrestack k}
    {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {S : (Z.prod A).toBasedCategory ⥤ᵇ A.toBasedCategory}
    {T : (Z.prod B).toBasedCategory ⥤ᵇ B.toBasedCategory}
    (hS : IsPullback (pointsMap (prodFst Z A)) (pointsMap S) Z.pointsProjection A.pointsProjection)
    (hT : IsPullback (pointsMap (prodFst Z B)) (pointsMap T) Z.pointsProjection B.pointsProjection)
    (w : S.comp F = (mapTimes Z F).comp T) :
    IsPullback (pointsMap S) (pointsMap (mapTimes Z F)) (pointsMap F) (pointsMap T) := by
  have s : IsPullback (pointsMap S) (pointsMap (mapTimes Z F) ≫ pointsMap (prodFst Z B))
      (pointsMap F ≫ B.pointsProjection) Z.pointsProjection := by
    rw [pointsMap_pointsProjection]
    exact hS.flip
  exact s.of_bot (congrArg pointsMap w) hT.flip

end Products

namespace LoopFamily

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {Z : ClassicalPrestack k}
  (u : LoopFamily H Z)

/-- Translation of some of the points. -/
theorem translate_framedRestrict {m n : ℕ} (φ : Fin m → Fin n) :
    (u.translate n).comp (framedRestrict k H φ) =
      (mapTimes Z (framedRestrict k H φ)).comp (u.translate m) := rfl

omit u

private theorem loops_eqToHom {R : CommAlgCat.{u} k} (g : LoopGroup k H R) :
    (DiscChange.ofUnit (eqToHom (rfl : R = R)) 1).loops H g = g := by
  rw [eqToHom_refl, DiscChange.ofUnit_id_one, DiscChange.loops_id]

private theorem inv_mul_loops_mem {R S : CommAlgCat.{u} k} {φ : R ⟶ S} {v : LoopGroup k H R}
    {w : LoopGroup k H S} (hv : (DiscChange.ofUnit φ 1).loops H v = w) {g : LoopGroup k H R}
    {g' : LoopGroup k H S}
    (h : (w * (DiscChange.ofUnit (eqToHom (rfl : S = S)) 1).loops H g')⁻¹ *
        (DiscChange.ofUnit φ 1).loops H
          (v * (DiscChange.ofUnit (eqToHom (rfl : R = R)) 1).loops H g) ∈
      (ArcGroup.toLoopGroup k H S).range) :
    g'⁻¹ * (DiscChange.ofUnit φ 1).loops H g ∈ (ArcGroup.toLoopGroup k H S).range := by
  rw [loops_eqToHom, loops_eqToHom, map_mul, hv] at h
  convert h using 1
  group

variable (u : LoopFamily H Z) (n : ℕ)

/-- **Translations are bijections** of the points over each point of the parameters. -/
theorem isPullback_translate : IsPullback (pointsMap (prodFst Z (framedChains k H n)))
    (pointsMap (u.translate n)) Z.pointsProjection (framedChains k H n).pointsProjection := by
  refine isPullback_nerveMap_of_existsUnique rfl (fun (z : Z.obj) (Q : FramedChain k H n) h => ?_)
    fun {x y : FiberProductPoint Z.toFinal (framedChains k H n).toFinal} f
      (g : FramedChain.Hom _ _) h => ?_
  · obtain ⟨R, l⟩ := Q
    obtain rfl : Z.p.obj z = R := h
    let Q : (framedChains k H n).obj := (⟨Z.p.obj z, fun i => (u.loop z)⁻¹ * l i⟩ :
      FramedChain k H n)
    refine ⟨(⟨z, Q, Iso.refl _, IsHomLift.id rfl⟩ :
      FiberProductPoint Z.toFinal (framedChains k H n).toFinal), ⟨rfl, ?_⟩, ?_⟩
    · exact congrArg (FramedChain.mk (Z.p.obj z)) (funext fun i =>
        (congrArg (u.loop z * ·) (loops_eqToHom _)).trans (mul_inv_cancel_left _ _))
    · rintro (P : FiberProductPoint Z.toFinal (framedChains k H n).toFinal) ⟨h₁, h₂⟩
      have e := P.base_eq
      obtain ⟨z', (Q' : FramedChain k H n), i, hi⟩ := P
      obtain ⟨R', l'⟩ := Q'
      obtain rfl : z' = z := h₁
      obtain rfl : R' = Z.p.obj z' := e
      refine LanglandsTheory.prodPoint_ext rfl (congrArg (FramedChain.mk (Z.p.obj z'))
        (funext fun i => ?_))
      rw [← congrFun (eq_of_heq (FramedChain.mk.inj h₂).2) i]
      exact ((inv_mul_cancel_left _ _).trans (loops_eqToHom _)).symm
  · have ex := x.base_eq
    have ey := y.base_eq
    have hx := LanglandsTheory.prodPoint_iso_hom x
    have hy := LanglandsTheory.prodPoint_iso_hom y
    obtain ⟨z, (X : FramedChain k H n), i, hi⟩ := x
    obtain ⟨z', (Y : FramedChain k H n), j, hj⟩ := y
    obtain ⟨R, l⟩ := X
    obtain ⟨S, l'⟩ := Y
    obtain rfl : R = Z.p.obj z := ex
    obtain rfl : S = Z.p.obj z' := ey
    obtain ⟨f, rfl⟩ : ∃ f' : z ⟶ z', f' = f := ⟨f, rfl⟩
    replace h : Z.p.map f = g.base := h.trans ((Category.id_comp _).trans (Category.comp_id _))
    have ha (i : Fin n) : (l' i)⁻¹ * (DiscChange.ofUnit (Z.p.map f) 1).loops H (l i) ∈
        (ArcGroup.toLoopGroup k H (Z.p.obj z')).range := by
      have hg := g.isArc i
      rw [← h] at hg
      exact inv_mul_loops_mem (u.loops_loop f) hg
    let t : FiberProductPoint.Hom (F := Z.toFinal) (G := (framedChains k H n).toFinal)
        ⟨z, (⟨Z.p.obj z, l⟩ : FramedChain k H n), i, hi⟩
        ⟨z', (⟨Z.p.obj z', l'⟩ : FramedChain k H n), j, hj⟩ :=
      ⟨f, (⟨Z.p.map f, ha⟩ : FramedChain.Hom ⟨Z.p.obj z, l⟩ ⟨Z.p.obj z', l'⟩), by
        rw [hx, hy]
        exact (Category.comp_id (Z.p.map f)).trans (Category.id_comp (Z.p.map f)).symm⟩
    refine ⟨t, ⟨rfl, FramedChain.Hom.ext h⟩, fun s hs => ?_⟩
    obtain ⟨s₁, s₂, hs'⟩ := s
    obtain rfl : s₁ = f := hs.1
    refine FiberProductPoint.Hom.ext rfl (FramedChain.Hom.ext ?_)
    rw [hx, hy] at hs'
    exact ((Category.comp_id (Z.p.map s₁)).symm.trans (hs'.trans (Category.id_comp _))).symm

omit u in
private theorem mul_inv_mul_mem {G : Type*} [Group G] (S : Subgroup G) (a b : G) :
    (a * b)⁻¹ * a * b ∈ S := by
  rw [mul_assoc, inv_mul_cancel]
  exact one_mem S

/-- **Chains of loops do not see translations**, since loops change the frame off the point. -/
def toTranslate : (prodSnd Z (framedChains k H n)).comp (pointsToLoops k H n) ⟶
    (u.translate n).comp (pointsToLoops k H n) where
  app (P : FiberProductPoint Z.toFinal (framedChains k H n).toFinal) :=
    (⟨DiscChange.ofUnit (eqToHom P.base_eq) 1, u.loop P.fst, fun i => mul_inv_mul_mem _ _ _⟩ :
      LoopChain.Hom ((pointsToLoops k H n).obj P.snd)
        ((pointsToLoops k H n).obj ((u.translate n).obj P)))
  naturality (P Q : FiberProductPoint Z.toFinal (framedChains k H n).toFinal) f := by
    refine LoopChain.Hom.ext ?_ ?_
    · have := FiberProductPoint.isHomLift_snd f
      refine (DiscChange.ofUnit_comp_one _ _).symm.trans (Eq.trans (congrArg
        (fun φ => DiscChange.ofUnit φ 1) ?_) (DiscChange.ofUnit_comp_one _ _))
      refine (congrArg (· ≫ eqToHom _) (IsHomLift.fac' (framedChains k H n).p (Z.p.map f.fst)
        f.snd)).trans ((Category.assoc _ _ _).trans (congrArg (eqToHom _ ≫ ·) ?_))
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
        (Category.comp_id _))
    · refine (congrArg (u.loop Q.fst * ·) (map_one _)).trans ((mul_one _).trans ?_)
      exact (u.loops_loop f.fst).symm.trans (one_mul _).symm
  isHomLift' (P : FiberProductPoint Z.toFinal (framedChains k H n).toFinal) :=
    IsHomLift.of_fac' _ _ _ P.base_eq rfl
      (((congrArg (eqToHom P.base_eq ≫ ·) (Category.id_comp (eqToHom _))).trans
        (Category.comp_id _)).symm)

end LoopFamily

end SatakeTheory.OneLabel

end
