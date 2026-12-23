import Canon.Lemmas.DerivedGeometry.AffineMorphism.SliceEdges
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SliceDiscretePoints
import Canon.Lemmas.InfinityCat.LeftClasses.Cells
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.CartesianInjections

/-!
# Closed base changes

Let edges over injective maps of algebras lift along a left fibration `π`.  If its base change to an
affine is affine again, the map of algebras is surjective: the initial point of the base change can
be moved to the image of this map.

## Main result

* `SatakeTheory.CoarseFunctor.surjective_hom_of_isStronglyInitial`
-/

universe v u

open CategoryTheory Limits Simplicial SSet InfinityCat DerivedGeometry
open SSet.Truncated.HomotopyCategory (homMk homMk_id)

namespace SatakeTheory.CoarseFunctor

/-- An edge of a pullback from edges of the factors with the same image. -/
theorem exists_edge_pullback {A B C : SSet.{v}} {f : A ⟶ C} {g : B ⟶ C}
    {w : (pullback f g) _⦋0⦌} {a : A _⦋0⦌} {b : B _⦋0⦌} (l : Edge a ((pullback.fst f g).app _ w))
    (m : Edge b ((pullback.snd f g).app _ w)) (h : f.app _ l.edge = g.app _ m.edge) :
    ∃ (w₀ : (pullback f g) _⦋0⦌) (e : Edge w₀ w), (pullback.fst f g).app _ w₀ = a ∧
      (pullback.snd f g).app _ e.edge = m.edge := by
  let E := yonedaEquiv (pullback.lift (yonedaEquiv.symm l.edge) (yonedaEquiv.symm m.edge)
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h]) : Δ[1] ⟶ pullback f g)
  have h₁ : (pullback.fst f g).app _ E = l.edge := by
    rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have h₂ : (pullback.snd f g).app _ E = m.edge := by
    rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  refine ⟨_, Edge.mk E rfl (LeftClass.pullback_vertex_ext ?_ ?_), ?_, h₂⟩
  · rw [δ_naturality_apply, h₁, l.tgt_eq]
  · rw [δ_naturality_apply, h₂, m.tgt_eq]
  · rw [δ_naturality_apply, h₁, l.src_eq]

variable {k : Type u} [CommRing k] {P Q : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}

/-- The map of algebras of an edge depends on the edge only. -/
theorem hom_eq_hom {R S : CommAlgCat.{u} k} {a a' b b' : P _⦋0⦌} {e : Edge a b} {e' : Edge a' b'}
    (h : e.edge = e'.edge) (ha : p.app _ a = discreteVertex R) (hb : p.app _ b = discreteVertex S)
    (ha' : p.app _ a' = discreteVertex R) (hb' : p.app _ b' = discreteVertex S) :
    DiscretePoint.hom (x := ⟨a, R, ha⟩) (y := ⟨b, S, hb⟩) e =
      DiscretePoint.hom (x := ⟨a', R, ha'⟩) (y := ⟨b', S, hb'⟩) e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  rfl

/-- **An affine base change along a map that lifts injections is closed.** -/
theorem surjective_hom_of_isStronglyInitial (hp : leftFibrations p) {π : Q ⟶ P}
    (hπ : leftFibrations π) (hL : LiftsInjections π p) (w : DiscretePoint p)
    (q : DiscretePoint (pullback.fst (altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P)) π ≫
      altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P) ≫ p)) (hq : IsStronglyInitial q.pt)
    (e : Edge (DiscretePoint.identity w).pt
      ((pullback.fst (altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P)) π).app _ q.pt)) :
    Function.Surjective
      (DiscretePoint.hom (x := DiscretePoint.identity w) (y := q.map _ rfl) e).hom := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  let σ := altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P)
  have hF : leftFibrations (pullback.fst σ π ≫ σ ≫ p) := leftHornInclusions.rlp.comp_mem _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hπ)
    (leftHornInclusions.rlp.comp_mem _ _ (altSlice.leftFibrations_forget _) hp)
  have := quasicategory_of_leftFibrations hF
  have hg : pullback.snd σ π ≫ π ≫ p = pullback.fst σ π ≫ σ ≫ p := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc]
  let x : DiscretePoint (σ ≫ p) := q.map _ rfl
  let z : DiscretePoint (π ≫ p) := q.map _ hg
  let y : DiscretePoint p := z.map π rfl
  have hxy : σ.app _ x.pt = y.pt := congrArg (fun h : _ ⟶ P => h.app _ q.pt) pullback.condition
  -- the image `A` of the map of algebras and a point `v` over it
  have key {R S : CommAlgCat.{u} k} (γ : R →ₐ[k] S) : ∃ (A : CommAlgCat.{u} k) (r : R →ₐ[k] A)
      (ι : A →ₐ[k] S), Function.Surjective r ∧ Function.Injective ι ∧ ι.comp r = γ :=
    ⟨.of k γ.range, γ.rangeRestrict, γ.range.val, γ.rangeRestrict_surjective,
      Subtype.val_injective, rfl⟩
  obtain ⟨A, r, ι, hr, hι, hγ⟩ := key (R := w.R) (S := q.R)
    (DiscretePoint.hom (x := DiscretePoint.identity w) (y := x) e).hom
  obtain ⟨v, hv, a₀, -, ha₀⟩ := DiscretePoint.exists_lift hp w (CommAlgCat.ofHom r)
  let v' : DiscretePoint p := ⟨v, A, hv⟩
  let b : Edge w.pt y.pt := (slicePointEdge x.pt).ofEq rfl hxy
  have hb : DiscretePoint.hom (x := w) (y := y) b =
      DiscretePoint.hom (x := DiscretePoint.identity w) (y := x) e := by
    rw [← DiscretePoint.hom_slicePointEdge w x e]
    exact hom_eq_hom (R := w.R) (S := q.R) (e := b) (e' := slicePointEdge x.pt) rfl w.over y.over
      w.over (x.map σ rfl).over
  obtain ⟨a, ha, ⟨t⟩⟩ := DiscretePoint.exists_factor hp (x := w) (y := v') (z := y) a₀ b
    (φ := CommAlgCat.ofHom ι) (by
      rw [ha₀, hb]
      exact CommAlgCat.hom_ext hγ)
  have ha' := DiscretePoint.hom_eq_of_edge (x := v') (y := y) ha
  -- the point of the base change over `v`
  obtain ⟨z₀, hz₀, e₀, ⟨t₀⟩⟩ := hL v' z a (by
    rw [ha']
    exact hι)
  obtain ⟨x₀, hx₀, hx₀'⟩ := DiscretePoint.exists_slicePoint (y := w) (z := v') a₀
  let c : Edge v y.pt := (e₀.map π).ofEq hz₀ rfl
  obtain ⟨t'⟩ : Nonempty (Edge.CompStruct a₀ c b) := by
    refine (TwoCells.nonempty_compStruct_iff a₀ c b).2
      (Eq.trans ?_ ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩))
    exact congrArg (homMk a₀.toTruncated ≫ ·) (((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (homMk_id _).symm)).trans
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t₀⟩))
  let d : Edge (σ.app _ x₀.pt) (σ.app _ x.pt) := c.ofEq hx₀.symm hxy.symm
  obtain ⟨l, hl⟩ := exists_edge_of_compStruct_slicePointEdge (d := d) (t'.ofEq hx₀'.symm rfl rfl)
  obtain ⟨q₀, i, hq₀, hi⟩ := exists_edge_pullback l e₀ hl
  let q' : DiscretePoint (pullback.fst σ π ≫ σ ≫ p) :=
    ⟨q₀, A, (congrArg (p.app _) ((congrArg _ hq₀).trans hx₀)).trans hv⟩
  have h₁ : DiscretePoint.hom (x := q') (y := q) i = CommAlgCat.ofHom ι := by
    have h := DiscretePoint.hom_comp (x := v') (y := v') (z := y) t₀
    rw [DiscretePoint.hom_id, Category.id_comp, ha'] at h
    rw [← h, ← DiscretePoint.hom_map (x := q') (y := q) i (pullback.snd _ π ≫ π) hg]
    exact hom_eq_hom (R := A) (S := q.R) (e := i.map (pullback.snd _ π ≫ π)) (e' := c)
      (congrArg (π.app _) hi) (q'.map _ hg).over (q.map _ hg).over hv y.over
  -- the initial point maps to it, so `ι` has a section
  obtain ⟨j⟩ := hq.nonempty_edge q₀
  obtain ⟨m, hm⟩ := DiscretePoint.exists_comp hF (x := q) (y := q') (z := q) j i
  rw [DiscretePoint.hom_eq_of_isStronglyInitial hq m (Edge.id q.pt), DiscretePoint.hom_id, h₁] at hm
  have h₂ {R S : CommAlgCat.{u} k} {f : R →ₐ[k] S} {g : S →ₐ[k] R} (h : .id k R = g.comp f) :
      Function.Surjective g := fun r => ⟨f r, (DFunLike.congr_fun h r).symm⟩
  have h₃ := congrArg CommAlgCat.Hom.hom hm
  rw [CommAlgCat.hom_id, CommAlgCat.hom_comp, CommAlgCat.hom_ofHom] at h₃
  have h₄ := (h₂ h₃).comp hr
  rw [← AlgHom.coe_comp, hγ] at h₄
  generalize DiscretePoint.hom (x := DiscretePoint.identity w) (y := x) e = γ at h₄
  exact h₄

end SatakeTheory.CoarseFunctor
