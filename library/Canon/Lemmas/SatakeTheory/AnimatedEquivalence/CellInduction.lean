import Canon.Lemmas.CobordismGeneral.Values.HoPullbackLifting
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.InfinityCat.CatLimits.SimplexSheafOver
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Weak equivalences of families of Kan complexes are checked on simplices

Let `F` and `G` give a Kan complex for every simplicial set over `K`, contravariantly, so that maps
into the values are glued from their restrictions to simplices and restriction to the boundary of a
simplex is a Kan fibration. A natural map from `F` to `G` that is a weak equivalence on every
simplex is a weak equivalence on every simplicial set over `K`.

The map is replaced by the projection of its mapping path space, and the lifts that make this
projection a trivial fibration are chosen one cell at a time.

## Main results

* `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_app_of_simplices`
-/

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

namespace SatakeTheory.AnimatedEquivalence

/-- A square of Kan complexes with horizontal weak equivalences and vertical Kan fibrations: the
mapping path space of the upper map is, up to a trivial fibration, that of the lower one over the
target of the upper map. -/
theorem rlp_monomorphisms_hoPullback_map {X Y X' Y' : SSet.{v}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex X'] [SSet.KanComplex Y'] {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {p : X ⟶ X'} {q : Y ⟶ Y'} [Fibration p] [Fibration q] (h : f ≫ q = p ≫ f')
    (hf : IsWeakEquivalence f) (hf' : IsWeakEquivalence f') :
    (MorphismProperty.monomorphisms SSet.{v}).rlp
      (hoPullback.map (f := f) (g := 𝟙 Y) (f' := f') (g' := q) p (𝟙 Y) q h rfl) := by
  have : Fibration (hoPullback.map (f := f) (g := 𝟙 Y) (f' := f') (g' := q) p (𝟙 Y) q h rfl) :=
    hoPullback.fibration_map p (𝟙 Y) q h rfl
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
    ((isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence hf' q).of_comp_right ?_)
  rw [hoPullback.map_snd, Category.comp_id]
  exact isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence hf (𝟙 Y)

variable {K : SSet.{u}}

/-- The inclusion of the boundary of a simplex over `K`. -/
noncomputable abbrev boundaryOver {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ K) :
    Over.mk (∂Δ[n].ι ≫ s) ⟶ Over.mk s :=
  Over.homMk ∂Δ[n].ι

variable {F G : (Over K)ᵒᵖ ⥤ SSet.{v}} (φ : F ⟶ G)
  (hF : ∀ W : SSet.{v}, SSet.IsSheafOnSimplicesOver (F ⋙ coyoneda.obj (op W)))
  (hG : ∀ W : SSet.{v}, SSet.IsSheafOnSimplicesOver (G ⋙ coyoneda.obj (op W)))
  [∀ C, SSet.KanComplex (F.obj C)] [∀ C, SSet.KanComplex (G.obj C)]
  (hFb : ∀ (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ K), Fibration (F.map (boundaryOver s).op))
  (hGb : ∀ (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ K), Fibration (G.map (boundaryOver s).op))
  (hφ : ∀ (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ K), IsWeakEquivalence (φ.app (op (Over.mk s))))

include hF hG hFb hGb hφ

/-- The step of the induction: a natural map is a weak equivalence on an object if it is one on the
boundaries of the non-degenerate simplices. -/
theorem isWeakEquivalence_app_of_boundaries (L : Over K)
    (hL : ∀ n : ℕ, (L.left.nonDegenerate n).Nonempty → ∀ s : (Δ[n] : SSet.{u}) ⟶ K,
      IsWeakEquivalence (φ.app (op (Over.mk (∂Δ[n].ι ≫ s))))) :
    IsWeakEquivalence (φ.app (op L)) := by
  suffices h : (MorphismProperty.monomorphisms SSet.{v}).rlp
      (hoPullback.snd (φ.app (op L)) (𝟙 (G.obj (op L)))) by
    have e := (isWeakEquivalence_hoPullback_lift_id (φ.app (op L))).comp
      (isWeakEquivalence_of_rlp_monomorphisms h)
    rwa [hoPullback.lift_snd] at e
  intro A W i (_ : Mono i)
  refine ⟨fun {a b} sq => ?_⟩
  let Ψ : (Over K)ᵒᵖ ⥤ Type v :=
    { obj := fun C => (W ⟶ F.obj C) × (Δ[1] ⊗ W ⟶ G.obj C)
      map := fun g => ↾fun q => (q.1 ≫ F.map g, q.2 ≫ G.map g) }
  have hΨ : SSet.IsSheafOnSimplicesOver Ψ := fun C x hx => by
    obtain ⟨z, hz, hz'⟩ := hF W C (fun n t => (x n t).1)
      fun m n θ t => congrArg Prod.fst (hx m n θ t)
    obtain ⟨M, hM, hM'⟩ := hG (Δ[1] ⊗ W) C (fun n t => (x n t).2)
      fun m n θ t => congrArg Prod.snd (hx m n θ t)
    exact ⟨(z, M), fun n t => Prod.ext (hz n t) (hM n t), fun q hq => Prod.ext
      (hz' _ fun n t => congrArg Prod.fst (hq n t)) (hM' _ fun n t => congrArg Prod.snd (hq n t))⟩
  let H : Δ[1] ⊗ A ⟶ G.obj (op L) := uncurry (a ≫ hoPullback.path _ _)
  obtain ⟨⟨z, M⟩, hz, hM, h₀, h₁⟩ := hΨ.exists_of_local (L := L)
    (fun C w q => i ≫ q.1 = (a ≫ hoPullback.fst _ _) ≫ F.map w.op ∧
      (Δ[1] : SSet.{v}) ◁ i ≫ q.2 = H ≫ G.map w.op ∧
      pathSpace.incl W 0 ≫ q.2 = q.1 ≫ φ.app (op C) ∧
      pathSpace.incl W 1 ≫ q.2 = b ≫ G.map w.op)
    (by
      rintro C D g w q ⟨h₁, h₂, h₃, h₄⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [op_comp, F.map_comp, ← Category.assoc (a ≫ _), ← h₁, Category.assoc]
        rfl
      · rw [op_comp, G.map_comp, ← Category.assoc H, ← h₂, Category.assoc]
        rfl
      · change pathSpace.incl W 0 ≫ q.2 ≫ G.map g.op = (q.1 ≫ F.map g.op) ≫ _
        rw [← Category.assoc, h₃, Category.assoc, Category.assoc, φ.naturality]
      · rw [op_comp, G.map_comp, ← Category.assoc b, ← h₄, Category.assoc]
        rfl)
    (by
      intro C w q hq
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine (hF _).hom_ext fun n t => (Category.assoc _ _ _).trans ((hq n t).1.trans ?_)
        rw [op_comp, F.map_comp, ← Category.assoc]
        rfl
      · refine (hG _).hom_ext fun n t => (Category.assoc _ _ _).trans ((hq n t).2.1.trans ?_)
        rw [op_comp, G.map_comp, ← Category.assoc]
        rfl
      · refine (hG _).hom_ext fun n t => (Category.assoc _ _ _).trans ((hq n t).2.2.1.trans ?_)
        change (q.1 ≫ F.map _) ≫ _ = (q.1 ≫ _) ≫ G.map _
        rw [Category.assoc, Category.assoc, φ.naturality]
      · refine (hG _).hom_ext fun n t => (Category.assoc _ _ _).trans ((hq n t).2.2.2.trans ?_)
        rw [op_comp, G.map_comp, ← Category.assoc]
        rfl)
    (by
      rintro n x hx s w - ⟨z', M'⟩ ⟨h₁, h₂, h₃, h₄⟩
      have := hFb n s
      have := hGb n s
      let f := φ.app (op (Over.mk s))
      let p := F.map (boundaryOver s).op
      let q := G.map (boundaryOver s).op
      have := rlp_monomorphisms_hoPullback_map (p := p) (q := q) (φ.naturality _).symm (hφ n s)
        (hL n ⟨x, hx⟩ s) i ‹_›
      let a' : A ⟶ hoPullback f (𝟙 _) := a ≫ hoPullback.map (F.map w.op) (G.map w.op) (G.map w.op)
        (φ.naturality _).symm ((Category.id_comp _).trans (Category.comp_id _).symm)
      let c : W ⟶ hoPullback (φ.app (op (Over.mk (∂Δ[n].ι ≫ s)))) q :=
        hoPullback.mk z' (b ≫ G.map w.op) (curry M')
          (by rw [pathSpace.comp_ev, uncurry_curry, h₃])
          (by rw [pathSpace.comp_ev, uncurry_curry, h₄, op_comp, G.map_comp, Category.assoc])
      have sq' : CommSq a' i
          (hoPullback.map (f := f) (g := 𝟙 _) p (𝟙 _) q (φ.naturality _).symm rfl) c := ⟨by
        refine hoPullback.hom_ext ?_ ?_ ?_
        · rw [Category.assoc, Category.assoc, Category.assoc, hoPullback.map_fst,
            hoPullback.map_fst_assoc, hoPullback.mk_fst, h₁, op_comp, F.map_comp, Category.assoc]
        · rw [Category.assoc, Category.assoc, Category.assoc, hoPullback.map_snd,
            hoPullback.map_snd_assoc, sq.w_assoc, Category.comp_id, hoPullback.mk_snd]
        · rw [Category.assoc, Category.assoc, Category.assoc, hoPullback.map_path,
            hoPullback.map_path_assoc, hoPullback.mk_path, ← curry_natural_left, h₂,
            curry_natural_right, curry_uncurry, op_comp, G.map_comp, Functor.map_comp,
            Category.assoc]⟩
      have e₁ := sq'.fac_left
      have e₂ := sq'.fac_right
      refine ⟨(sq'.lift ≫ hoPullback.fst _ _, uncurry (sq'.lift ≫ hoPullback.path _ _)),
        Prod.ext ?_ ?_, ?_, ?_, ?_, ?_⟩
      · have e := congrArg (· ≫ hoPullback.fst _ _) e₂
        rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst] at e
        exact (Category.assoc _ _ _).trans e
      · have e := congrArg (· ≫ hoPullback.path _ _) e₂
        rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path, ← Category.assoc] at e
        exact (uncurry_natural_right _ _).symm.trans ((congrArg uncurry e).trans (uncurry_curry _))
      · have e := congrArg (· ≫ hoPullback.fst _ _) e₁
        rw [Category.assoc, Category.assoc, hoPullback.map_fst] at e
        exact e.trans (Category.assoc _ _ _).symm
      · have e := congrArg (· ≫ hoPullback.path _ _) e₁
        rw [Category.assoc, Category.assoc, hoPullback.map_path, ← Category.assoc a] at e
        exact (uncurry_natural_left _ _).symm.trans ((congrArg uncurry e).trans
          (uncurry_natural_right _ _))
      · rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀, Category.assoc]
      · have e := congrArg (· ≫ hoPullback.snd _ _) e₂
        rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd, Category.comp_id] at e
        rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁, Category.comp_id, e])
  rw [op_id, CategoryTheory.Functor.map_id, Category.comp_id] at hz hM h₁
  exact ⟨⟨{
    l := hoPullback.mk z b (curry M) (by rw [pathSpace.comp_ev, uncurry_curry, h₀])
      (by rw [pathSpace.comp_ev, uncurry_curry, h₁, Category.comp_id])
    fac_left := hoPullback.hom_ext (by rw [Category.assoc, hoPullback.mk_fst, hz])
      (by rw [Category.assoc, hoPullback.mk_snd, sq.w])
      (by
        rw [Category.assoc, hoPullback.mk_path, ← curry_natural_left, hM]
        exact curry_uncurry _)
    fac_right := hoPullback.mk_snd _ _ _ _ _ }⟩⟩

/-- **A natural map of families of Kan complexes that is a weak equivalence on every simplex is one
on every object.** -/
theorem isWeakEquivalence_app_of_simplices (L : Over K) : IsWeakEquivalence (φ.app (op L)) := by
  suffices h : ∀ (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ K),
      IsWeakEquivalence (φ.app (op (Over.mk (∂Δ[n].ι ≫ s)))) from
    isWeakEquivalence_app_of_boundaries φ hF hG hFb hGb hφ L fun n _ => h n
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine fun s => isWeakEquivalence_app_of_boundaries φ hF hG hFb hGb hφ _ fun m ⟨y, hy⟩ => ?_
    refine ih m (Nat.lt_of_not_le fun hm => ?_)
    rw [SSet.mem_nonDegenerate_iff_notMem_degenerate] at hy
    exact hy ((Set.ext_iff.1
      (SSet.degenerate_eq_univ_of_hasDimensionLT (∂Δ[n] : SSet.{u}) n m hm) y).2 trivial)

end SatakeTheory.AnimatedEquivalence
