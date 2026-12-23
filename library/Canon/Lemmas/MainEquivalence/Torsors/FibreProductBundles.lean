import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.Torsors.FibreProduct
import Canon.MainEquivalence.TypeTower

/-!
# Bundles for a fibre product of groups

Let `B` be the fibre product of `P` and `B'` over `M`.  A bundle for `B` is a pair of bundles for
`P` and `B'` with the same bundle for `M`, and maps of bundles for `B` are pairs of maps.

## Main results

* `MainEquivalence.exists_inducedSquare`: the two bundles for `M` induced from a bundle for `B`
  agree.
* `MainEquivalence.exists_torsor_of_square`: a pair of torsors with the same torsor for `M` comes
  from a torsor for `B`.
* `MainEquivalence.existsUnique_map_of_induced`: maps of bundles for `B` are pairs of maps.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open Opposite ClassicalLanglands LanglandsTheory.BunPicard

namespace MainEquivalence

/-- A map of bundles on one algebra is an isomorphism. -/
theorem isIso_of_map {k : Type u} [CommRing k] {X M : Over (Spec (CommRingCat.of k))} [GrpObj M]
    {E E' : BunPoint X M} (m : E ⟶ E') (h : IsIso m.map) : IsIso m :=
  have := BunPoint.isStronglyCocartesian m
  have : IsIso ((BunPoint.toAlgebra X M).map m) := h
  Functor.IsStronglyCocartesian.isIso_of_base_isIso (BunPoint.toAlgebra X M)
    ((BunPoint.toAlgebra X M).map m) m

variable {k : Type u} [CommRing k] {X B B' P M : Over (Spec (CommRingCat.of k))} [GrpObj B]
  [GrpObj B'] [GrpObj P] [GrpObj M] {a : B ⟶ P} {ρ : B ⟶ B'} {π : P ⟶ M} {i : B' ⟶ M} [IsMonHom a]
  [IsMonHom ρ] [IsMonHom π] [IsMonHom i] [IsAffineHom B'.hom] [Flat B'.hom]
  [LocallyOfFinitePresentation B'.hom] [IsAffineHom P.hom] [Flat P.hom]
  [LocallyOfFinitePresentation P.hom] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom]

variable (X) in
/-- In a square of groups the two induced bundles agree. -/
theorem exists_inducedSquare (w : a ≫ π = ρ ≫ i) :
    ∃ (β : inducedFunctor X ρ ⋙ inducedFunctor X i ≅ inducedFunctor X a ⋙ inducedFunctor X π)
      (b : ∀ E : BunPoint X B,
        inducedAlong π (inducedAlong a E.torsor) ⟶ inducedAlong i (inducedAlong ρ E.torsor)),
      ∀ E : BunPoint X B, (β.hom.app E).map = 𝟙 _ ∧ (β.hom.app E).torsor.hom = (b E).hom ∧
        toInducedAlong a E.torsor ≫ toInducedAlong π (inducedAlong a E.torsor) ≫ (b E).hom =
          toInducedAlong ρ E.torsor ≫ toInducedAlong i (inducedAlong ρ E.torsor) := by
  let θ := inducedSteps X w.symm
  let θ' := inducedSteps X (rfl : a ≫ π = a ≫ π)
  have hθ (E : BunPoint X B) : IsIso (θ.app E) := isIso_of_map _ (by
    rw [map_inducedSteps]
    exact inferInstanceAs (IsIso (𝟙 E.algebra)))
  have hθ' (E : BunPoint X B) : IsIso (θ'.app E) := isIso_of_map _ (by
    rw [map_inducedSteps]
    exact inferInstanceAs (IsIso (𝟙 E.algebra)))
  have : IsIso θ := NatIso.isIso_of_isIso_app _
  have : IsIso θ' := NatIso.isIso_of_isIso_app _
  have hm (E : BunPoint X B) : ((asIso θ ≪≫ (asIso θ').symm).hom.app E).map = 𝟙 E.algebra := by
    have h₁ : θ'.app E ≫ (inv θ').app E = 𝟙 _ := by rw [← NatTrans.comp_app, IsIso.hom_inv_id]; rfl
    have h : (θ'.app E).map ≫ ((inv θ').app E).map = 𝟙 _ := congrArg BunPoint.Hom.map h₁
    rw [map_inducedSteps] at h
    change (θ.app E).map ≫ ((inv θ').app E).map = _
    rw [map_inducedSteps]
    exact h
  refine ⟨asIso θ ≪≫ (asIso θ').symm, fun E =>
    (((asIso θ ≪≫ (asIso θ').symm).hom.app E).torsor.toIso
      ((congrArg (fun m : E.algebra ⟶ E.algebra => X ◁ (algSpec (.of k)).map m.op) (hm E)).trans
        (by simp; rfl))).hom, fun E => ⟨hm E, rfl, ?_⟩⟩
  have h₂ : (inv θ').app E ≫ θ'.app E = 𝟙 _ := by rw [← NatTrans.comp_app, IsIso.inv_hom_id]; rfl
  have h : (θ'.app E).torsor.hom ≫ ((inv θ').app E).torsor.hom = 𝟙 _ :=
    congrArg (fun m => m.torsor.hom) h₂
  have h' : (toInducedAlong a E.torsor ≫ toInducedAlong π (inducedAlong a E.torsor)) ≫
      ((inv θ').app E).torsor.hom = toInducedAlong (a ≫ π) E.torsor :=
    (congrArg (· ≫ ((inv θ').app E).torsor.hom) (toInducedAlong_inducedSteps rfl E)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (toInducedAlong (a ≫ π) E.torsor ≫ ·) h).trans
        (Category.comp_id _)))
  refine Eq.trans ?_ (toInducedAlong_inducedSteps w.symm E)
  exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (θ.app E).torsor.hom) h'))

section Maps

variable (hP : IsPullback a ρ π i) [Flat π.left] [Surjective π.left]
  [LocallyOfFinitePresentation π.left]

include hP in
/-- A torsor for a fibre product of groups is the fibre product of the induced torsors. -/
theorem isPullback_toInducedAlong_square {Y : Over (Spec (CommRingCat.of k))}
    {E : SchemeTorsor B Y}
    {b : inducedAlong π (inducedAlong a E) ⟶ inducedAlong i (inducedAlong ρ E)}
    (hb : toInducedAlong a E ≫ toInducedAlong π (inducedAlong a E) ≫ b.hom =
      toInducedAlong ρ E ≫ toInducedAlong i (inducedAlong ρ E)) :
    IsPullback (toInducedAlong ρ E) (toInducedAlong a E) (toInducedAlong i (inducedAlong ρ E))
      (toInducedAlong π (inducedAlong a E) ≫ b.hom) :=
  isPullback_of_along hP.flip (act_toInducedAlong i _)
    (by rw [reassoc_of% act_toInducedAlong, b.act_hom, comp_lift_assoc]; simp)
    (toInducedAlong_proj i _) (by rw [Category.assoc, b.hom_proj, toInducedAlong_proj]) hb.symm
    (toInducedAlong_proj ρ _) (act_toInducedAlong ρ _) (act_toInducedAlong a _)

include hP in
/-- **Maps of torsors for a fibre product of groups** are pairs of maps of the induced torsors. -/
theorem existsUnique_mapOver_of_square {Y Y' : Over (Spec (CommRingCat.of k))} {g : Y' ⟶ Y}
    {E : SchemeTorsor B Y} {E' : SchemeTorsor B Y'}
    {b : inducedAlong π (inducedAlong a E) ⟶ inducedAlong i (inducedAlong ρ E)}
    (hb : toInducedAlong a E ≫ toInducedAlong π (inducedAlong a E) ≫ b.hom =
      toInducedAlong ρ E ≫ toInducedAlong i (inducedAlong ρ E))
    {b' : inducedAlong π (inducedAlong a E') ⟶ inducedAlong i (inducedAlong ρ E')}
    (hb' : toInducedAlong a E' ≫ toInducedAlong π (inducedAlong a E') ≫ b'.hom =
      toInducedAlong ρ E' ≫ toInducedAlong i (inducedAlong ρ E'))
    (x : MapOver g (inducedAlong a E') (inducedAlong a E))
    (y : MapOver g (inducedAlong ρ E') (inducedAlong ρ E))
    (h : (inducedMapOver π x).hom ≫ b.hom = b'.hom ≫ (inducedMapOver i y).hom) :
    ∃! m : MapOver g E' E, inducedMapOver a m = x ∧ inducedMapOver ρ m = y := by
  have hE := isPullback_toInducedAlong_square hP hb
  have w : (toInducedAlong ρ E' ≫ y.hom) ≫ toInducedAlong i (inducedAlong ρ E) =
      (toInducedAlong a E' ≫ x.hom) ≫ toInducedAlong π (inducedAlong a E) ≫ b.hom := by
    rw [Category.assoc, ← toInducedAlong_inducedMapOver, ← reassoc_of% hb', ← h,
      toInducedAlong_inducedMapOver_assoc, Category.assoc]
  have hp : hE.lift _ _ w ≫ E.proj = E'.proj ≫ g := by
    rw [← toInducedAlong_proj ρ, hE.lift_fst_assoc, Category.assoc, y.isPullback.w,
      toInducedAlong_proj_assoc]
  have ha : E'.act ≫ hE.lift _ _ w = lift (fst _ _ ≫ hE.lift _ _ w) (snd _ _) ≫ E.act := by
    apply hE.hom_ext
    · simp [reassoc_of% act_toInducedAlong, act_toInducedAlong, y.act_hom, comp_lift_assoc]
    · simp [reassoc_of% act_toInducedAlong, act_toInducedAlong, x.act_hom, comp_lift_assoc]
  let t : MapOver g E' E := ⟨hE.lift _ _ w, isPullback_of_equivariant _ hp ha, ha⟩
  refine ⟨t, ⟨(eq_inducedMapOver t (hE.lift_snd _ _ w).symm).symm,
    (eq_inducedMapOver t (hE.lift_fst _ _ w).symm).symm⟩, fun m hm => ?_⟩
  obtain ⟨rfl, rfl⟩ := hm
  refine MapOver.ext (hE.hom_ext ?_ ?_)
  · rw [hE.lift_fst, toInducedAlong_inducedMapOver]
  · rw [hE.lift_snd, toInducedAlong_inducedMapOver]

include hP in
/-- **Torsors with the same induced torsor** come from a torsor for the fibre product of groups. -/
theorem exists_torsor_of_square {Y : Over (Spec (CommRingCat.of k))} {g : Y ⟶ Y} (hg : g = 𝟙 Y)
    {T : SchemeTorsor P Y} {T' : SchemeTorsor B' Y}
    (v : MapOver g (inducedAlong π T) (inducedAlong i T')) :
    ∃ (Z : SchemeTorsor B Y) (x : MapOver g (inducedAlong a Z) T)
      (y : MapOver g (inducedAlong ρ Z) T'),
      ∀ b : inducedAlong π (inducedAlong a Z) ⟶ inducedAlong i (inducedAlong ρ Z),
        toInducedAlong a Z ≫ toInducedAlong π (inducedAlong a Z) ≫ b.hom =
          toInducedAlong ρ Z ≫ toInducedAlong i (inducedAlong ρ Z) →
        (inducedMapOver π x).hom ≫ v.hom = b.hom ≫ (inducedMapOver i y).hom := by
  have hv : v.hom ≫ (inducedAlong i T').proj = (inducedAlong π T).proj := by
    rw [v.isPullback.w, hg, Category.comp_id]
  obtain ⟨Z, q, p, hZ, hq, hqa, hpa⟩ := exists_fibreProduct hP.flip (act_toInducedAlong i T')
    (b := toInducedAlong π T ≫ v.hom)
    (by rw [reassoc_of% act_toInducedAlong, v.act_hom, comp_lift_assoc]; simp)
    (toInducedAlong_proj i _) (by rw [Category.assoc, hv, toInducedAlong_proj])
  have hp : p ≫ T.proj = Z.proj := by
    rw [← toInducedAlong_proj π, ← hv, ← hq, ← toInducedAlong_proj i T', hZ.w_assoc, Category.assoc]
  obtain ⟨x, ⟨hx, hx₁, hx₂⟩, -⟩ := existsUnique_induced_desc a (toInducedAlong a Z)
    (toInducedAlong_proj a Z) (act_toInducedAlong a Z) (q := g) (F := T) p (by simp [hp, hg]) hpa
  obtain ⟨y, ⟨hy, hy₁, hy₂⟩, -⟩ := existsUnique_induced_desc ρ (toInducedAlong ρ Z)
    (toInducedAlong_proj ρ Z) (act_toInducedAlong ρ Z) (q := g) (F := T') q (by simp [hq, hg]) hqa
  let x' : MapOver g (inducedAlong a Z) T := ⟨x, isPullback_of_equivariant x hx₁ hx₂, hx₂⟩
  let y' : MapOver g (inducedAlong ρ Z) T' := ⟨y, isPullback_of_equivariant y hy₁ hy₂, hy₂⟩
  refine ⟨Z, x', y', fun b hb => ?_⟩
  have h₁ : toInducedAlong π _ ≫ (inducedMapOver π x').hom = x ≫ toInducedAlong π T :=
    toInducedAlong_inducedMapOver x'
  have h₂ : toInducedAlong i _ ≫ (inducedMapOver i y').hom = y ≫ toInducedAlong i T' :=
    toInducedAlong_inducedMapOver y'
  refine (existsUnique_induced_desc (a ≫ π) (toInducedAlong a Z ≫ toInducedAlong π _) (by simp)
    (SatakeTheory.Tori.act_toInducedAlong_toInducedAlong a π Z) (q := g) (F := inducedAlong i T')
    (q ≫ toInducedAlong i T') (by simp [hq, hg]) ?_).unique ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
  · rw [reassoc_of% hqa, act_toInducedAlong, comp_lift_assoc, hP.w]
    simp
  · rw [Category.assoc, reassoc_of% h₁, reassoc_of% hx, hZ.w]
  · rw [Category.assoc, hv, (inducedMapOver π x').isPullback.w]
  · exact ((inducedMapOver π x').comp v).act_hom
  · rw [Category.assoc, reassoc_of% hb, h₂, reassoc_of% hy]
  · rw [Category.assoc, (inducedMapOver i y').isPullback.w, b.hom_proj_assoc]
  · rw [reassoc_of% b.act_hom, (inducedMapOver i y').act_hom, comp_lift_assoc]
    simp

variable {β : inducedFunctor X ρ ⋙ inducedFunctor X i ≅ inducedFunctor X a ⋙ inducedFunctor X π}
  {b : ∀ E : BunPoint X B,
    inducedAlong π (inducedAlong a E.torsor) ⟶ inducedAlong i (inducedAlong ρ E.torsor)}
  (hβ : ∀ E : BunPoint X B, (β.hom.app E).map = 𝟙 _ ∧ (β.hom.app E).torsor.hom = (b E).hom ∧
    toInducedAlong a E.torsor ≫ toInducedAlong π (inducedAlong a E.torsor) ≫ (b E).hom =
      toInducedAlong ρ E.torsor ≫ toInducedAlong i (inducedAlong ρ E.torsor))

include hP hβ

/-- **Maps of bundles for a fibre product of groups** are pairs of maps of the induced bundles. -/
theorem existsUnique_map_of_induced {E E' : BunPoint X B}
    (x : (inducedFunctor X a).obj E ⟶ (inducedFunctor X a).obj E')
    (y : (inducedFunctor X ρ).obj E ⟶ (inducedFunctor X ρ).obj E') (hxy : x.map = y.map)
    (h : β.hom.app E ≫ (inducedFunctor X π).map x = (inducedFunctor X i).map y ≫ β.hom.app E') :
    ∃! m : E ⟶ E', (inducedFunctor X a).map m = x ∧ (inducedFunctor X ρ).map m = y := by
  obtain ⟨f, x⟩ := x
  obtain ⟨f', y⟩ := y
  obtain rfl : f = f' := hxy
  have h₁ : (inducedMapOver π x).hom ≫ (b E).hom = (b E').hom ≫ (inducedMapOver i y).hom :=
    ((congrArg ((inducedMapOver π x).hom ≫ ·) (hβ E).2.1).symm.trans
      (congrArg (fun m => m.torsor.hom) h)).trans
        (congrArg (· ≫ (inducedMapOver i y).hom) (hβ E').2.1)
  obtain ⟨m, ⟨rfl, rfl⟩, hm⟩ := existsUnique_mapOver_of_square hP (hβ E).2.2 (hβ E').2.2 x y h₁
  refine ⟨⟨f, m⟩, ⟨rfl, rfl⟩, fun n ⟨h₂, h₃⟩ => ?_⟩
  obtain ⟨f', n⟩ := n
  obtain rfl : f' = f := congrArg BunPoint.Hom.map h₂
  exact BunPoint.Hom.ext rfl (congrArg MapOver.hom (hm n
    ⟨MapOver.ext (congrArg (fun m => m.torsor.hom) h₂),
      MapOver.ext (congrArg (fun m => m.torsor.hom) h₃)⟩))

end Maps

end MainEquivalence

end
