import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories
import Canon.Lemmas.InfinityCat.SectionsSmall.FunctorFibre
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallBases
import Canon.Lemmas.StatementNotions.ModulesPresentable.Lifts

/-!
# Small fillers of modules over an algebra, with no smallness of the monoidal base

Let `r : M ⟶ A` be left tensored over `p` with an underlying infinity-category that has small
fillers.  Its base change along a map to `A` from a quasicategory with small sets of simplices
has small fillers, so the lifts of an algebra do, and with them the left modules over it.  In
contrast to `InfinityCat.hasSmallFillers_leftModulesOver` nothing is asked of `A`, as in Lurie,
*Higher algebra*, Corollary 4.2.3.7.

## Main results

* `InfinityCat.ModulesPresentable.hasSmallFillers_pullback`
* `InfinityCat.ModulesPresentable.hasSmallFillers_leftModulesOver`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat.ModulesPresentable

variable {A M K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The base change of a left-tensored infinity-category along a map from a small simplicial set
has small fillers when the underlying infinity-category has. -/
theorem hasSmallFillers_pullback (hr : IsLeftTensored p r)
    (hU : HasSmallFillers.{w} (tensoredUnderlying p r : SSet.{u}))
    (hK : ∀ d, Small.{w} (K.obj d)) (α : K ⟶ A) : HasSmallFillers.{w} (pullback r α) := by
  intro n σ
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let I := {b : Δ[n + 1] ⟶ K // D.ι ≫ b = σ ≫ pullback.snd r α}
  have : Small.{w} (Δ[n + 1] ⟶ K) := small_hom_of_finite hK
  choose T hT cls hcls using fun b : I => exists_small_lifts_over_simplex hr hU (b.1 ≫ α)
    (σ ≫ pullback.fst r α) (by rw [Category.assoc, pullback.condition, reassoc_of% b.2])
  let Ext := {f : Δ[n + 1] ⟶ pullback r α // D.ι ≫ f = σ}
  let rec' : Ext → Σ b : I, T b := fun f =>
    ⟨⟨f.1 ≫ pullback.snd r α, by rw [← Category.assoc, f.2]⟩,
      cls _ ⟨f.1 ≫ pullback.fst r α, by rw [← Category.assoc, f.2],
        by simp only [Category.assoc, pullback.condition]⟩⟩
  have := hT
  refine ⟨Set.range fun z : Set.range rec' => z.2.choose.1, small_range _, ?_, fun f hf => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact z.2.choose.2
  let z : Set.range rec' := ⟨rec' ⟨f, hf⟩, _, rfl⟩
  refine ⟨_, ⟨z, rfl⟩, ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : Ext, z.2.choose = g := ⟨_, rfl⟩
  have he : rec' g = rec' ⟨f, hf⟩ := hg ▸ z.2.choose_spec
  dsimp only
  rw [hg]
  have hb : g.1 ≫ pullback.snd r α = f ≫ pullback.snd r α :=
    congrArg (fun c : Σ b : I, T b => c.1.1) he
  obtain ⟨H, H₀, H₁, HA, Hr⟩ : ∃ H : Δ[n + 1] ⊗ Δ[1] ⟶ M,
      ι₀ ≫ H = f ≫ pullback.fst r α ∧ ι₁ ≫ H = g.1 ≫ pullback.fst r α ∧
        (D.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ σ ≫ pullback.fst r α ∧
          H ≫ r = fst _ _ ≫ (f ≫ pullback.snd r α) ≫ α := by
    let b₀ : I := ⟨f ≫ pullback.snd r α, by rw [← Category.assoc, hf]⟩
    have key : ∀ (b : I) (hgb : g.1 ≫ pullback.snd r α = b.1) (t : T b),
        (⟨b, t⟩ : Σ b : I, T b) = rec' g → t = cls b ⟨g.1 ≫ pullback.fst r α,
          by rw [← Category.assoc, g.2],
          by simp only [Category.assoc, pullback.condition, ← hgb]⟩ := fun b hgb t ht => by
      obtain rfl : b = ⟨g.1 ≫ pullback.snd r α, by rw [← Category.assoc, g.2]⟩ :=
        Subtype.ext hgb.symm
      exact eq_of_heq (Sigma.mk.inj_iff.1 ht).2
    obtain ⟨H, h⟩ := hcls b₀ _ _ (key b₀ hb _ he.symm)
    exact ⟨H, h⟩
  refine ⟨pullback.lift H (fst _ _ ≫ f ≫ pullback.snd r α)
    (by rw [Hr]; simp only [Category.assoc]), ?_, ?_, ?_⟩
  · exact pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, H₀])
      (by rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc])
  · exact pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, H₁])
      (by rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, hb])
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, HA]
      simp only [Category.assoc]
      rw [reassoc_of% hf]
    · rw [Category.assoc, pullback.lift_snd, whiskerRight_fst_assoc]
      simp only [Category.assoc]

/-- The lifts to `M` of a map into `A` are the sections of its base change: the two
quasicategories of lifts are isomorphic. -/
theorem exists_iso_functorFibre (r : M ⟶ A) (a : ((ihom K).obj A) _⦋0⦌) :
    Nonempty ((fibre ((ihom K).map r) a : SSet.{u}) ≅
      fibre ((ihom K).map (pullback.snd r (homOfVertex a))) (homVertexEquiv K K (𝟙 K))) := by
  let π := pullback.snd r (homOfVertex a)
  let s := homVertexEquiv K K (𝟙 K)
  let F : ((ihom K).obj M).Subcomplex := fibre ((ihom K).map r) a
  let E : ((ihom K).obj (pullback r (homOfVertex a))).Subcomplex := fibre ((ihom K).map π) s
  have hs : homOfVertex s = 𝟙 K := by
    rw [← (homVertexEquiv K K).symm_apply_apply (𝟙 K), homVertexEquiv_symm_eq_lift_ev,
      homOfVertex, MonoidalClosed.uncurry_eq, ← Category.assoc]
    congr 1
  have hF : uncurry F.ι ≫ r = fst K _ ≫ homOfVertex a := by
    rw [← uncurry_natural_right, fibre_ι_comp, uncurry_const_homOfVertex]
  have hE : uncurry E.ι ≫ π = fst K _ := by
    rw [← uncurry_natural_right, fibre_ι_comp, uncurry_const_homOfVertex, hs, Category.comp_id]
  let to' : (F : SSet.{u}) ⟶ E :=
    Subcomplex.lift (curry (pullback.lift (uncurry F.ι) (fst K _) hF))
      (range_le_fibre _ _ _ (by
        rw [← curry_natural_right, pullback.lift_snd, ← curry_uncurry (SSet.const s),
          uncurry_const_homOfVertex, hs, Category.comp_id]))
  let from' : (E : SSet.{u}) ⟶ F :=
    Subcomplex.lift (curry (uncurry E.ι ≫ pullback.fst r (homOfVertex a)))
      (range_le_fibre _ _ _ (by
        rw [← curry_natural_right, Category.assoc, pullback.condition, reassoc_of% hE,
          ← curry_uncurry (SSet.const a), uncurry_const_homOfVertex]))
  have hto : uncurry (to' ≫ E.ι) = pullback.lift (uncurry F.ι) (fst K _) hF := by
    rw [Subcomplex.lift_ι, uncurry_curry]
  have hfrom : uncurry (from' ≫ F.ι) = uncurry E.ι ≫ pullback.fst r (homOfVertex a) := by
    rw [Subcomplex.lift_ι, uncurry_curry]
  refine ⟨⟨to', from', ?_, ?_⟩⟩
  · rw [← cancel_mono F.ι, Category.id_comp, Category.assoc]
    refine uncurry_injective ?_
    rw [uncurry_natural_left, hfrom, ← Category.assoc, ← uncurry_natural_left, hto,
      pullback.lift_fst]
  · rw [← cancel_mono E.ι, Category.id_comp, Category.assoc]
    refine uncurry_injective ?_
    rw [uncurry_natural_left, hto]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ← uncurry_natural_left, hfrom]
    · rw [Category.assoc, pullback.lift_snd, whiskerLeft_fst, hE]

/-- The left modules over an algebra have small fillers when the underlying infinity-category
has; nothing is asked of the monoidal infinity-category. -/
theorem hasSmallFillers_leftModulesOver (hr : IsLeftTensored p r)
    (hU : HasSmallFillers.{w} (tensoredUnderlying p r : SSet.{u}))
    (a : (algebraObjects p) _⦋0⦌) : HasSmallFillers.{w} (leftModulesOver p r a) := by
  let N : SSet.{u} := nerve (DeltaN.{u} 1)ᵒᵖ
  let π : pullback r (homOfVertex a.1) ⟶ N := pullback.snd r (homOfVertex a.1)
  have : InnerFibration π := Straightening.innerFibration_of_isPullback
    (IsPullback.of_hasPullback r (homOfVertex a.1)) hr.innerFibration
  have : Quasicategory (pullback r (homOfVertex a.1)) := quasicategory_of_innerFibration π
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : InnerFibration (pullback.snd r (homOfVertex a.1)) := ‹InnerFibration π›
  obtain ⟨e⟩ := exists_iso_functorFibre r a.1
  obtain ⟨i, _, hi⟩ := exists_full_mono_leftModulesOver r a
  exact ((hasSmallFillers_functorFibre (K := NDelta.{u} 1) (pullback.snd r (homOfVertex a.1))
    (hasSmallFillers_pullback hr hU (small_NDelta_obj 1) _)
    (hasSmallFillers_of_small (small_NDelta_obj 1)) (small_NDelta_obj 1) _).of_iso e).of_full_mono
      i hi

end InfinityCat.ModulesPresentable
