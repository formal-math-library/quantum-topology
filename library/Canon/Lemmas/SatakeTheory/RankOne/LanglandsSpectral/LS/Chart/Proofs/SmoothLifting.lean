import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.InfinityCat.LeftClasses.Cells
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineMorphism.DiagonalPushout
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.SmoothFactor
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothPoints.SmoothCoverDescent

/-!
# Points with smooth paths agree when they agree modulo a square-zero ideal

If the paths of a left fibration over animated algebras are smooth affine over their ends and a map
is surjective on `π₀` with square-zero kernel, two points over its source with joined transports are
joined: the affine of paths between them has a point over the target, which lifts.

## Main results

* `LanglandsSpectral.exists_retraction_of_smooth`: lifting of points of smooth algebras.
* `LanglandsSpectral.π₀_mk_eq_of_smooth_ends`: the theorem.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry
open InfinityCat.LeftLocalization MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

/-- A point of a smooth algebra over the quotient by a square-zero ideal lifts. -/
theorem exists_retraction_of_smooth {k A B C : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] (φ : A →ₐ[k] C) (θ : C →ₐ[k] B)
    (hφ : φ.toRingHom.Smooth) (hsurj : Function.Surjective (θ.comp φ))
    (hsq : ∀ x y, θ (φ x) = 0 → θ (φ y) = 0 → x * y = 0) :
    ∃ r : C →ₐ[k] A, r.comp φ = AlgHom.id k A := by
  let := φ.toRingHom.toAlgebra
  let := (θ.comp φ).toRingHom.toAlgebra
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have : Algebra.Smooth A C := hφ
  let θ' : C →ₐ[A] B := { θ.toRingHom with commutes' := fun _ => rfl }
  have hker : IsNilpotent (RingHom.ker (Algebra.ofId A B).toRingHom) := ⟨2, by
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    exact fun x hx y hy => Ideal.mem_bot.2 (hsq x y hx hy)⟩
  let r := Algebra.FormallySmooth.liftOfSurjective θ' (Algebra.ofId A B) hsurj hker
  exact ⟨r.restrictScalars k, AlgHom.ext fun a => r.commutes a⟩

variable {k : Type u} [Field k] [CharZero k]

/-- The faces of the segment are its two constant points. -/
theorem δ_eq_const (i : Fin 2) :
    (SSet.stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm (i.succAbove 0)) := by
  refine SSet.yonedaEquiv.injective (stdSimplex.obj₀Equiv.injective ?_)
  rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  fin_cases i <;> rfl

/-- A point of the vertical paths between two points over one algebra that are joined. -/
theorem exists_path_of_π₀_mk_eq {B : SSet.{u}} [Quasicategory B] {W : Over B}
    (hW : leftFibrations W.hom) {u : B _⦋0⦌}
    {x y : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌} (h : π₀.mk x = π₀.mk y) :
    ∃ P : (VerticalPath W.hom) _⦋0⦌,
      (VerticalPath.source W.hom).app _ P =
          (pullback.fst _ _ : _ ⟶ W.left).app _ x ∧
        (VerticalPath.target W.hom).app _ P =
          (pullback.fst _ _ : _ ⟶ W.left).app _ y := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW u
  obtain ⟨ε⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
  let Φ : Δ[0] ⊗ Δ[1] ⟶ W.left :=
    snd _ _ ≫ SSet.yonedaEquiv.symm (ε.map (pullback.fst W.hom (SSet.const (X := Δ[0]) u))).edge
  have hΦ : Φ ≫ W.hom = fst _ _ ≫ SSet.const u := by
    rw [Category.assoc, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      pullback.condition]
    simp only [SSet.comp_const]
  let P := VerticalPath.curry W.hom Φ hΦ
  refine ⟨SSet.yonedaEquiv P, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev]
    have e : (ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) ≫ snd _ _ = SSet.stdSimplex.δ 1 := by
      rw [ι₀_snd]; exact (δ_eq_const 1).symm
    rw [← Category.assoc, e, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (ε.map _).src_eq
  · rw [← SSet.yonedaEquiv_comp, VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev]
    have e : (ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) ≫ snd _ _ = SSet.stdSimplex.δ 0 := by
      rw [ι₁_snd]; exact (δ_eq_const 0).symm
    rw [← Category.assoc, e, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (ε.map _).tgt_eq

/-- The ends of a vertical path over a point are joined in the fibre. -/
theorem π₀_mk_eq_of_path {B : SSet.{u}} [Quasicategory B] {W : Over B} (hW : leftFibrations W.hom)
    {u : B _⦋0⦌} {x y : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌}
    (P : (VerticalPath W.hom) _⦋0⦌)
    (hx : (VerticalPath.source W.hom).app _ P = (pullback.fst _ _ : _ ⟶ W.left).app _ x)
    (hy : (VerticalPath.target W.hom).app _ P = (pullback.fst _ _ : _ ⟶ W.left).app _ y) :
    π₀.mk x = π₀.mk y := by
  refine (transports_id_iff hW).1 ?_
  let L : Δ[1] ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1] :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
  let h : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ W.left := P.1
  have hP : (SSet.yonedaEquiv.symm P ▷ Δ[1]) ≫ VerticalPath.ev W.hom = h :=
    VerticalPath.yonedaEquiv_symm_ev W.hom P
  have h₀ : (VerticalPath.source W.hom).app _ P = SSet.yonedaEquiv (ι₀ ≫ h) := by
    rw [← hP, ← VerticalPath.comp_source, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have h₁ : (VerticalPath.target W.hom).app _ P = SSet.yonedaEquiv (ι₁ ≫ h) := by
    rw [← hP, ← VerticalPath.comp_target, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have e₀ : SSet.stdSimplex.δ 1 ≫ L = ι₀ := CartesianMonoidalCategory.hom_ext _ _
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
      rw [Category.assoc, lift_snd, Category.comp_id, ι₀_snd]
      exact δ_eq_const 1)
  have e₁ : SSet.stdSimplex.δ 0 ≫ L = ι₁ := CartesianMonoidalCategory.hom_ext _ _
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
      rw [Category.assoc, lift_snd, Category.comp_id, ι₁_snd]
      exact δ_eq_const 0)
  let δ : Edge ((pullback.fst _ _ : _ ⟶ W.left).app _ x)
      ((pullback.fst _ _ : _ ⟶ W.left).app _ y) :=
    Edge.mk (SSet.yonedaEquiv (L ≫ h))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, e₀, ← h₀, hx])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, e₁, ← h₁, hy])
  have hu : W.hom.app _ (SSet.yonedaEquiv (ι₀ ≫ h)) = u := by rw [← h₀, hx, hom_app_fst]
  refine ⟨δ, Edge.id u, ?_, HomotopyCategory.homMk_id _⟩
  change W.hom.app _ (SSet.yonedaEquiv (L ≫ h)) = _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, show h ≫ W.hom = fst _ _ ≫ ι₀ ≫ h ≫ W.hom from P.2,
    ← hu, ← SSet.yonedaEquiv_comp, Edge.id_edge, Category.assoc]
  obtain ⟨a, ha⟩ : ∃ a, ι₀ ≫ h ≫ W.hom = SSet.const a :=
    ⟨_, SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm⟩
  rw [ha, SSet.comp_const, SSet.comp_const, SSet.yonedaEquiv_const]
  exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => B.map g.op a) (Subsingleton.elim _ _)

/-- Two points that have joined transports along an edge with a left inverse are joined; the
transports are read on a pair of points with a path between its members. -/
theorem π₀_mk_eq_of_pair {B : SSet.{u}} [Quasicategory B] {W : Over B} (hW : leftFibrations W.hom)
    {a b : B _⦋0⦌} (i : Edge a b) {r : hoObj b ⟶ hoObj a} (hir : edgeClass i ≫ r = 𝟙 _)
    {x x' : (pullback W.hom (SSet.const (X := Δ[0]) a)) _⦋0⦌}
    {z : (pullback W.hom W.hom) _⦋0⦌}
    (hz₁ : (pullback.fst W.hom W.hom).app _ z = (pullback.fst _ _ : _ ⟶ W.left).app _ x)
    (hz₂ : (pullback.snd W.hom W.hom).app _ z = (pullback.fst _ _ : _ ⟶ W.left).app _ x')
    (P : (VerticalPath W.hom) _⦋0⦌) (j : Edge z ((VerticalPath.ends W.hom).app _ P))
    (hj : W.hom.app _ ((pullback.fst W.hom W.hom).app _ j.edge) = i.edge) :
    π₀.mk x = π₀.mk x' := by
  have h₁ : (pullback.fst W.hom W.hom).app _ ((VerticalPath.ends W.hom).app _ P) =
      (VerticalPath.source W.hom).app _ P := by
    rw [← NatTrans.comp_app_apply, VerticalPath.ends_fst]
  have h₂ : (pullback.snd W.hom W.hom).app _ ((VerticalPath.ends W.hom).app _ P) =
      (VerticalPath.target W.hom).app _ P := by
    rw [← NatTrans.comp_app_apply, VerticalPath.ends_snd]
  have hj' : W.hom.app _ ((pullback.snd W.hom W.hom).app _ j.edge) = i.edge :=
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := W.hom) (g := W.hom)) _) j.edge).symm.trans hj
  have hb : W.hom.app _ ((VerticalPath.source W.hom).app _ P) = b :=
    (congrArg (W.hom.app _) h₁).symm.trans ((((j.map (pullback.fst W.hom W.hom)).map
      W.hom).tgt_eq).symm.trans ((congrArg (B.δ 0) hj).trans i.tgt_eq))
  have hb' : W.hom.app _ ((VerticalPath.target W.hom).app _ P) = b :=
    (congrArg (W.hom.app _) h₂).symm.trans ((((j.map (pullback.snd W.hom W.hom)).map
      W.hom).tgt_eq).symm.trans ((congrArg (B.δ 0) hj').trans i.tgt_eq))
  obtain ⟨xc, hxc⟩ := exists_fibre_point _ hb
  obtain ⟨xc', hxc'⟩ := exists_fibre_point _ hb'
  have hc₁ : Transports (edgeClass i) x xc :=
    Transports.of_edge i ((j.map (pullback.fst W.hom W.hom)).ofEq hz₁ (h₁.trans hxc.symm)) hj
  have hc₂ : Transports (edgeClass i) x' xc' :=
    Transports.of_edge i ((j.map (pullback.snd W.hom W.hom)).ofEq hz₂ (h₂.trans hxc'.symm)) hj'
  exact ((hc₁.inv hW hir).congr hW (π₀_mk_eq_of_path hW P hxc.symm hxc'.symm) rfl).π₀_mk_eq hW
    (hc₂.inv hW hir)

/-- A smooth map with a map over it to a target with square-zero kernel on `π₀` has a left
inverse. -/
theorem exists_leftInverse_of_isSmooth {a b c : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    (i : Edge a b) (hi : animatedAlgebras.IsSmooth i.edge) {g₁ : Edge b c} {g : Edge a c}
    (hcomp : edgeClass i ≫ edgeClass g₁ = edgeClass g)
    (hsurj : Function.Surjective (nerve.homEquiv (g.map (animatedAlgebras.piZero k))).hom)
    (hsq : ∀ x y, (nerve.homEquiv (g.map (animatedAlgebras.piZero k))).hom x = 0 →
      (nerve.homEquiv (g.map (animatedAlgebras.piZero k))).hom y = 0 → x * y = 0) :
    ∃ r : Edge b a, edgeClass i ≫ edgeClass r = 𝟙 _ := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨sg⟩ := (TwoCells.nonempty_compStruct_iff i g₁ g).2 hcomp
  have hθ : nerve.homEquiv (g.map (animatedAlgebras.piZero k)) =
      nerve.homEquiv (i.map (animatedAlgebras.piZero k)) ≫
        nerve.homEquiv (g₁.map (animatedAlgebras.piZero k)) :=
    (nerve.homEquiv_comp (sg.map (animatedAlgebras.piZero k))).symm
  rw [hθ] at hsurj hsq
  obtain ⟨r₀, hr₀⟩ := exists_retraction_of_smooth
    (nerve.homEquiv (i.map (animatedAlgebras.piZero k))).hom
    (nerve.homEquiv (g₁.map (animatedAlgebras.piZero k))).hom
    ((animatedAlgebras.homEquiv_map_piZero_iff (P := fun f => f.Smooth)
      RingHom.Smooth.respectsIso i).2 hi.2) hsurj hsq
  obtain ⟨r, hr, -⟩ := animatedAlgebras.exists_factor_of_isSmooth
    (isEquivalence_toAnimated k) i hi (Edge.id a) (CommAlgCat.ofHom r₀)
    ((CommAlgCat.hom_ext hr₀).trans
      ((congrArg nerve.homEquiv (Edge.map_id (f := animatedAlgebras.piZero k) (x₀ := a))).trans
        (nerve.homEquiv_id _)).symm)
  exact ⟨r, hr.trans (HomotopyCategory.homMk_id _)⟩

/-- **Two points whose paths are smooth are joined** when their transports along a map that is
surjective on `π₀` with square-zero kernel are. -/
theorem π₀_mk_eq_of_smooth_ends {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : leftFibrations W.hom)
    (hends : IsAffineMorphismWith (pullback.fst W.hom W.hom ≫ W.hom)
      {e | animatedAlgebras.IsSmooth e} (VerticalPath.ends W.hom))
    {u v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} {g : Edge u v}
    (hsurj : Function.Surjective (nerve.homEquiv (g.map (animatedAlgebras.piZero k))).hom)
    (hsq : ∀ x y, (nerve.homEquiv (g.map (animatedAlgebras.piZero k))).hom x = 0 →
      (nerve.homEquiv (g.map (animatedAlgebras.piZero k))).hom y = 0 → x * y = 0)
    {x x' : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌}
    {y : (pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌}
    (hx : Transports (edgeClass g) x y) (hx' : Transports (edgeClass g) x' y) :
    π₀.mk x = π₀.mk x' := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hW
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hW)
  have := quasicategory_of_leftFibrations hW.leftFibrations_ends
  let p := W.hom
  let q := pullback.fst p p ≫ p
  let fx := (pullback.fst _ _ : _ ⟶ W.left).app _ x
  let fx' := (pullback.fst _ _ : _ ⟶ W.left).app _ x'
  -- the transports along `g` itself, with a path between them
  obtain ⟨t, ht, ε, hε⟩ := LeftClass.exists_edge_from hW (hom_app_fst x) g
  obtain ⟨t', ht', ε', hε'⟩ := LeftClass.exists_edge_from hW (hom_app_fst x') g
  obtain ⟨ty, rfl⟩ := exists_fibre_point t ht
  obtain ⟨ty', rfl⟩ := exists_fibre_point t' ht'
  have hy : π₀.mk ty = π₀.mk ty' :=
    ((Transports.of_edge g ε hε).π₀_mk_eq hW hx).trans
      (hx'.π₀_mk_eq hW (Transports.of_edge g ε' hε'))
  obtain ⟨P, hP₀, hP₁⟩ := exists_path_of_π₀_mk_eq hW hy
  obtain ⟨z, hz₁, hz₂⟩ := LeftClass.exists_pullback_vertex (f := p) (g := p) fx fx'
    ((hom_app_fst x).trans (hom_app_fst x').symm)
  let E := SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm ε.edge)
    (SSet.yonedaEquiv.symm ε'.edge)
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]; exact congrArg _ (hε.trans hε'.symm)) :
      Δ[1] ⟶ pullback p p)
  have hE₁ : (pullback.fst p p).app _ E = ε.edge := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hE₂ : (pullback.snd p p).app _ E = ε'.edge := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  let e : Edge z ((VerticalPath.ends p).app _ P) := Edge.mk E
    (LeftClass.pullback_vertex_ext
      ((δ_naturality_apply _ _ _).trans ((congrArg _ hE₁).trans (ε.src_eq.trans hz₁.symm)))
      ((δ_naturality_apply _ _ _).trans ((congrArg _ hE₂).trans (ε'.src_eq.trans hz₂.symm))))
    (LeftClass.pullback_vertex_ext
      (((δ_naturality_apply _ _ _).trans ((congrArg _ hE₁).trans ε.tgt_eq)).trans
        (hP₀.symm.trans (by rw [← NatTrans.comp_app_apply, VerticalPath.ends_fst])))
      (((δ_naturality_apply _ _ _).trans ((congrArg _ hE₂).trans ε'.tgt_eq)).trans
        (hP₁.symm.trans (by rw [← NatTrans.comp_app_apply, VerticalPath.ends_snd]))))
  -- the affine of paths between `x` and `x'`
  let τ := altSlice.forget (SSet.const z : Δ[0] ⟶ pullback p p)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hs := HomInitial.isStronglyInitial_identity z
  have hτz : τ.app _ (sliceIdentity z) = z := SSet.yonedaEquiv_const z
  obtain ⟨c, i, hc, hi⟩ := hends.exists_edge_pullback Prestack.isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge (leftFibrations_diagonalObj hW) hτ hs
  obtain ⟨w, hw, hwe⟩ := exists_slicePointEdge_eq e
  obtain ⟨r, hr₁, hr₂⟩ :=
    LeftClass.exists_pullback_vertex (f := τ) (g := VerticalPath.ends p) w P hw
  obtain ⟨l⟩ := hc.nonempty_edge r
  -- the edges of algebras
  let u' := q.app _ (τ.app _ ((pullback.fst τ (VerticalPath.ends p)).app _ c))
  let i₀ : Edge u u' := ((i.map τ).map q).ofEq
    ((congrArg (q.app _) hτz).trans ((congrArg (p.app _) hz₁).trans (hom_app_fst x))) rfl
  let g₁ : Edge u' v := (((l.map (pullback.fst τ (VerticalPath.ends p))).map τ).map q).ofEq rfl
    ((congrArg (q.app _) ((congrArg (τ.app _) hr₁).trans hw)).trans
      ((congrArg (p.app _) ((by rw [← NatTrans.comp_app_apply, VerticalPath.ends_fst] :
        (pullback.fst p p).app _ ((VerticalPath.ends p).app _ P) =
          (VerticalPath.source p).app _ P).trans hP₀)).trans (hom_app_fst ty)))
  have hcomp : edgeClass i₀ ≫ edgeClass g₁ = edgeClass g := by
    have : Quasicategory (altSlice (SSet.const z : Δ[0] ⟶ pullback p p)) :=
      quasicategory_of_leftFibrations hτ
    obtain ⟨a, ⟨sa⟩⟩ := InfinityCat.exists_compStruct i
      ((l.map (pullback.fst τ (VerticalPath.ends p))).ofEq rfl hr₁)
    have h₀ : ∀ {b : (pullback p p) _⦋0⦌} (hb : τ.app _ w = b) (f : Edge z b),
        f.edge = (slicePointEdge w).edge →
          HomotopyCategory.homMk ((a.map τ).ofEq hτz hb).toTruncated =
            HomotopyCategory.homMk f.toTruncated := by
      rintro b rfl f hf
      obtain rfl : f = slicePointEdge w := Edge.ext hf
      exact (homMk_slicePointEdge a _ rfl).symm
    have hu : q.app _ z = u := (congrArg (p.app _) hz₁).trans (hom_app_fst x)
    have hv : q.app _ ((VerticalPath.ends p).app _ P) = v :=
      (congrArg (p.app _) ((by rw [← NatTrans.comp_app_apply, VerticalPath.ends_fst] :
        (pullback.fst p p).app _ ((VerticalPath.ends p).app _ P) =
          (VerticalPath.source p).app _ P).trans hP₀)).trans (hom_app_fst ty)
    have hge : (e.map q).ofEq hu hv = g :=
      Edge.ext ((congrArg (p.app _) hE₁).trans hε)
    have h₂ := homMk_map_ofEq q (h₀ hw e hwe.symm) hu hv
    rw [hge] at h₂
    refine Eq.trans ?_ h₂
    let st := (sa.map τ).map q
    exact (TwoCells.nonempty_compStruct_iff _ _ _).1
      ⟨Edge.CompStruct.mk st.simplex st.d₂ st.d₀ st.d₁⟩
  obtain ⟨cE, hid⟩ := exists_leftInverse_of_isSmooth i₀ hi hcomp hsurj hsq
  have hPc : τ.app _ ((pullback.fst τ (VerticalPath.ends p)).app _ c) =
      (VerticalPath.ends p).app _ ((pullback.snd τ (VerticalPath.ends p)).app _ c) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := τ) (g := VerticalPath.ends p)) _) c
  exact π₀_mk_eq_of_pair hW i₀ hid hz₁ hz₂ _ ((i.map τ).ofEq hτz hPc) rfl

end SatakeTheory.RankOne.LanglandsSpectral

end
