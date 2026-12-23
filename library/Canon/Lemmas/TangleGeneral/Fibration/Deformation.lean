import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Extension of a fibration which is a deformation retract

Let `q : W ⟶ B` be a Kan fibration and `A` a subcomplex of `B`. If a subcomplex of the part of `W`
over `A` is a deformation retract of it by a deformation over `A`, then it is the part over `A` of
a subcomplex of `W` which is still fibred over `B`: the simplices all of whose faces over `A` lie
in it. The deformation needed comes from a span of trivial fibrations between a fibration over `A`
and the part over `A` of a fibration over `B`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  Opposite Limits

open scoped SSet.modelCategoryQuillen

namespace TangleGeneral

/-- Equal maps of simplicial sets have equal values. -/
theorem app_congr {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) (n : SimplexCategoryᵒᵖ)
    (x : X.obj n) : f.app n x = g.app n x :=
  h ▸ rfl

/-- Two maps on `S ⊗ J` and `R ⊗ J` that agree over `S ⊓ R` are restrictions of one map on
`(S ⊔ R) ⊗ J`. -/
theorem exists_glue_tensor {K J W : SSet.{u}} (S R : K.Subcomplex)
    (f : (S : SSet.{u}) ⊗ J ⟶ W) (g : (R : SSet.{u}) ⊗ J ⟶ W)
    (h : ∀ (n : SimplexCategoryᵒᵖ) (x : K.obj n) (hS : x ∈ S.obj n) (hR : x ∈ R.obj n)
      (t : J.obj n), f.app n (⟨x, hS⟩, t) = g.app n (⟨x, hR⟩, t)) :
    ∃ φ : ((S ⊔ R : K.Subcomplex) : SSet.{u}) ⊗ J ⟶ W,
      SSet.Subcomplex.homOfLE le_sup_left ▷ J ≫ φ = f ∧
        SSet.Subcomplex.homOfLE le_sup_right ▷ J ≫ φ = g := by
  classical
  refine ⟨{ app := fun n => ↾fun x => if hx : x.1.1 ∈ S.obj n then f.app n (⟨_, hx⟩, x.2)
              else g.app n (⟨_, x.1.2.resolve_left hx⟩, x.2)
            naturality := fun n n' θ => ?_ }, ?_, ?_⟩
  · ext ⟨⟨x, hx⟩, t⟩
    by_cases hS : x ∈ S.obj n
    · refine (dif_pos (S.map θ hS)).trans ?_
      refine Eq.trans ?_ (congrArg (W.map θ) (dif_pos hS).symm)
      exact NatTrans.naturality_apply f θ ((⟨x, hS⟩, t) : ((S : SSet.{u}) ⊗ J).obj n)
    · refine Eq.trans ?_ (congrArg (W.map θ) (dif_neg hS).symm)
      refine Eq.trans ?_
        (NatTrans.naturality_apply g θ ((⟨x, hx.resolve_left hS⟩, t) : ((R : SSet.{u}) ⊗ J).obj n))
      by_cases hS' : K.map θ x ∈ S.obj n'
      · exact (dif_pos hS').trans (h n' _ hS' (R.map θ (hx.resolve_left hS)) _)
      · exact dif_neg hS'
  · ext n ⟨⟨x, hx⟩, t⟩
    exact dif_pos hx
  · ext n ⟨⟨x, hx⟩, t⟩
    by_cases hS : x ∈ S.obj n
    · exact (dif_pos hS).trans (h n x hS hx t)
    · exact dif_neg hS

/-- **A deformation retract over a subcomplex of the base extends to a fibration.** -/
theorem exists_subcomplex_fibration_of_deformation {B W W₀ Y : SSet.{u}} (q : W ⟶ B)
    [Fibration q] (A : B.Subcomplex) (t : W₀ ⟶ W) [Mono t]
    (ht : SSet.Subcomplex.range t = A.preimage q) (k : Y ⟶ W₀) (r : W₀ ⟶ Y)
    (H : W₀ ⊗ Δ[1] ⟶ W) (hq : H ≫ q = fst _ _ ≫ t ≫ q) (h₀ : SSet.ι₀ ≫ H = t)
    (h₁ : SSet.ι₁ ≫ H = r ≫ k ≫ t) (hk : k ▷ Δ[1] ≫ H = fst _ _ ≫ k ≫ t) :
    ∃ S : W.Subcomplex, S ⊓ A.preimage q = SSet.Subcomplex.range (k ≫ t) ∧
      Fibration (S.ι ≫ q) := by
  let S : W.Subcomplex :=
    { obj := fun n => {w | ∀ (m : SimplexCategoryᵒᵖ) (θ : n ⟶ m),
        q.app m (W.map θ w) ∈ A.obj m →
          W.map θ w ∈ (SSet.Subcomplex.range (k ≫ t)).obj m}
      map := fun {n n'} τ w hw m θ => by
        rw [← Functor.map_comp_apply]
        exact hw m (τ ≫ θ) }
  refine ⟨S, le_antisymm ?_ ?_, ?_⟩
  · rintro n w ⟨hw, hA⟩
    have := hw n (𝟙 n)
    rw [Functor.map_id_apply] at this
    exact this hA
  · rintro n _ ⟨y, rfl⟩
    refine ⟨fun m θ _ => ?_, (ht.le n) ⟨k.app n y, rfl⟩⟩
    exact (SSet.Subcomplex.range (k ≫ t)).map θ ⟨y, rfl⟩
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro Λ D j hj
  refine ⟨fun {top σ} sq => ?_⟩
  have : Mono j := SSet.modelCategoryQuillen.J_le_monomorphisms _ hj
  have := (SSet.modelCategoryQuillen.fibration_iff q).1 inferInstance j hj
  have sq' : CommSq (top ≫ S.ι) j q σ := ⟨by rw [Category.assoc]; exact sq.w⟩
  let x := sq'.lift
  -- the part of the simplex over `A`, and its lift to `W₀`
  let C : D.Subcomplex := A.preimage σ
  have hC : SSet.Subcomplex.range (C.ι ≫ x) ≤ SSet.Subcomplex.range t := by
    rw [ht]
    rintro n _ ⟨⟨d, hd⟩, rfl⟩
    change (sq'.lift ≫ q).app n d ∈ A.obj n
    rw [sq'.fac_right]
    exact hd
  let x₀ : (C : SSet.{u}) ⟶ W₀ :=
    SSet.Subcomplex.lift (C.ι ≫ x) hC ≫ inv (SSet.Subcomplex.toRange t)
  have hx₀ : x₀ ≫ t = C.ι ≫ x := by
    simp only [x₀, Category.assoc]
    rw [IsIso.inv_comp_eq (SSet.Subcomplex.toRange t) |>.2 (SSet.Subcomplex.toRange_ι t).symm]
    rfl
  let R : D.Subcomplex := SSet.Subcomplex.range j
  obtain ⟨φ, hφC, hφR⟩ := exists_glue_tensor C R (x₀ ▷ Δ[1] ≫ H) (fst _ _ ≫ R.ι ≫ x)
    (fun n d hdC hdR s => by
      obtain ⟨l, rfl⟩ := hdR
      have hl : x.app n (j.app n l) = (top.app n l).1 :=
        app_congr sq'.fac_left n l
      obtain ⟨y, hy⟩ : (top.app n l).1 ∈ (SSet.Subcomplex.range (k ≫ t)).obj n := by
        have h := (top.app n l).2 n (𝟙 n)
        rw [Functor.map_id_apply] at h
        refine h ?_
        rw [← hl]
        change (sq'.lift ≫ q).app n _ ∈ A.obj n
        rw [sq'.fac_right]
        exact hdC
      have h0 : x₀.app n ⟨j.app n l, hdC⟩ = k.app n y := by
        refine (mono_iff_injective (t.app n)).1 inferInstance ?_
        exact (app_congr hx₀ n _).trans
          (hl.trans hy.symm)
      change H.app n (x₀.app n ⟨j.app n l, hdC⟩, s) = x.app n (j.app n l)
      rw [h0, hl, ← hy]
      exact app_congr hk n (y, s))
  have hφq : φ ≫ q = (C ⊔ R).ι ▷ Δ[1] ≫ fst _ _ ≫ σ := by
    ext n ⟨⟨d, hd⟩, s⟩
    change q.app n (φ.app n (⟨d, hd⟩, s)) = σ.app n d
    rcases hd with hd | hd
    · have h := app_congr hφC n
        ((⟨d, hd⟩, s) : ((C : SSet.{u}) ⊗ Δ[1]).obj n)
      refine (congrArg (q.app n) h).trans ?_
      refine (app_congr hq n _).trans ?_
      refine (congrArg (q.app n) (app_congr hx₀ n ⟨d, hd⟩)).trans ?_
      exact app_congr sq'.fac_right n d
    · have h := app_congr hφR n
        ((⟨d, hd⟩, s) : ((R : SSet.{u}) ⊗ Δ[1]).obj n)
      exact (congrArg (q.app n) h).trans
        (app_congr sq'.fac_right n d)
  obtain ⟨G, hGq, hGφ, hG₀⟩ := HigherCat.exists_lift_cylinder_of_mono (C ⊔ R).ι
    (fst _ _ ≫ σ) φ 0 x hφq (by rw [sq'.fac_right]; rfl) (by
      ext n ⟨d, hd⟩
      rcases hd with hd | hd
      · refine ((app_congr hφC n
          (SSet.ι₀.app n (⟨d, hd⟩ : C.obj n))).trans ?_).symm
        refine (app_congr h₀ n _).trans ?_
        exact app_congr hx₀ n ⟨d, hd⟩
      · exact (app_congr hφR n
          (SSet.ι₀.app n (⟨d, hd⟩ : R.obj n))).symm)
  -- the end of the deformation lies in `S`
  let x' : D ⟶ W := SSet.ι₁ ≫ G
  have hx'q : x' ≫ q = σ := by
    simp only [x', Category.assoc, hGq]
    rfl
  have hx'C : ∀ (n : SimplexCategoryᵒᵖ) (d : D.obj n) (hd : d ∈ C.obj n),
      x'.app n d = t.app n (k.app n (r.app n (x₀.app n ⟨d, hd⟩))) := by
    intro n d hd
    refine (app_congr hGφ n
      (SSet.ι₁.app n (⟨d, Or.inl hd⟩ : (C ⊔ R).obj n))).trans ?_
    refine (app_congr hφC n
      (SSet.ι₁.app n (⟨d, hd⟩ : C.obj n))).trans ?_
    exact app_congr h₁ n _
  have hx'S : SSet.Subcomplex.range x' ≤ S := by
    rintro n _ ⟨d, rfl⟩ m θ hm
    rw [← NatTrans.naturality_apply x' θ d] at hm ⊢
    have hd : D.map θ d ∈ C.obj m := by
      change σ.app m (D.map θ d) ∈ A.obj m
      rw [← hx'q]
      exact hm
    rw [hx'C m _ hd]
    exact ⟨_, rfl⟩
  refine CommSq.HasLift.mk' ⟨SSet.Subcomplex.lift x' hx'S, ?_, ?_⟩
  · rw [← cancel_mono S.ι, Category.assoc, SSet.Subcomplex.lift_ι]
    ext n l
    refine (app_congr hGφ n
      (SSet.ι₁.app n (⟨j.app n l, Or.inr ⟨l, rfl⟩⟩ : (C ⊔ R).obj n))).trans ?_
    refine (app_congr hφR n
      (SSet.ι₁.app n (⟨j.app n l, ⟨l, rfl⟩⟩ : R.obj n))).trans ?_
    exact app_congr sq'.fac_left n l
  · rw [SSet.Subcomplex.lift_ι_assoc]
    exact hx'q

/-- Maps into the total space of a map lifting against monomorphisms which agree on a subobject
and over the base are homotopic relative to it, over the base. -/
theorem exists_homotopy_of_rlp_monomorphisms {K K' Z X : SSet.{u}} {w : Z ⟶ X}
    (hw : (MorphismProperty.monomorphisms SSet.{u}).rlp w) (j : K' ⟶ K)
    (f₀ f₁ : K ⟶ Z) (hj : j ≫ f₀ = j ≫ f₁) (hf : f₀ ≫ w = f₁ ≫ w) :
    ∃ G : K ⊗ Δ[1] ⟶ Z, SSet.ι₀ ≫ G = f₀ ∧ SSet.ι₁ ≫ G = f₁ ∧
      G ≫ w = fst _ _ ≫ f₀ ≫ w ∧ j ▷ Δ[1] ≫ G = fst _ _ ≫ j ≫ f₀ := by
  classical
  let v (i : Fin 2) (n : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u}).obj n :=
    SSet.stdSimplex.const 1 i n
  let U : (K ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    { obj := fun n => {z | z.2 = v 0 n ∨ z.2 = v 1 n ∨ z.1 ∈ (SSet.Subcomplex.range j).obj n}
      map := by
        rintro n n' θ ⟨x, s⟩ (rfl | rfl | hs)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ((SSet.Subcomplex.range j).map θ hs)) }
  have hagree : ∀ (n : SimplexCategoryᵒᵖ), ∀ x ∈ (SSet.Subcomplex.range j).obj n,
      f₀.app n x = f₁.app n x := by
    rintro n _ ⟨y, rfl⟩
    exact app_congr hj n y
  have hv : ∀ n, v 0 n ≠ v 1 n := fun n h => by
    have h' := congrArg (fun s : (Δ[1] : SSet.{u}).obj n =>
      (SSet.stdSimplex.asOrderHom s 0 : Fin 2)) h
    exact absurd (show (0 : Fin 2) = 1 from h') (by decide)
  let f : (U : SSet.{u}) ⟶ Z :=
    { app := fun n => ↾fun z => if z.1.2 = v 1 n then f₁.app n z.1.1 else f₀.app n z.1.1
      naturality := fun n n' θ => by
        ext ⟨⟨x, s⟩, hs⟩
        change (if (Δ[1] : SSet.{u}).map θ s = v 1 n' then f₁.app n' (K.map θ x)
          else f₀.app n' (K.map θ x)) = Z.map θ (if s = v 1 n then f₁.app n x else f₀.app n x)
        by_cases h : s = v 1 n
        · subst h
          rw [if_pos rfl, if_pos (by rfl), NatTrans.naturality_apply]
        · rw [if_neg h, ← NatTrans.naturality_apply]
          split_ifs with h'
          · rcases hs with h0 | h1 | hs
            · refine absurd ?_ (hv n')
              change (Δ[1] : SSet.{u}).map θ s = _ at h'
              rw [show s = v 0 n from h0] at h'
              exact h'
            · exact absurd h1 h
            · exact (hagree n' _ ((SSet.Subcomplex.range j).map θ hs)).symm
          · rfl }
  have hfw : f ≫ w = U.ι ≫ fst _ _ ≫ f₀ ≫ w := by
    ext n ⟨⟨x, s⟩, hs⟩
    change w.app n (if s = v 1 n then f₁.app n x else f₀.app n x) = w.app n (f₀.app n x)
    split_ifs
    · exact (app_congr hf n x).symm
    · rfl
  have := hw U.ι (inferInstanceAs (Mono U.ι))
  have sq : CommSq f U.ι w (fst _ _ ≫ f₀ ≫ w) := ⟨hfw⟩
  have hl : ∀ (n : SimplexCategoryᵒᵖ) (z : (K ⊗ Δ[1] : SSet.{u}).obj n) (hz : z ∈ U.obj n),
      sq.lift.app n z = f.app n ⟨z, hz⟩ := fun n z hz =>
    app_congr sq.fac_left n ⟨z, hz⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right, ?_⟩
  · ext n x
    refine (hl n (x, v 0 n) (Or.inl rfl)).trans ?_
    exact if_neg (hv n)
  · ext n x
    refine (hl n (x, v 1 n) (Or.inr (Or.inl rfl))).trans ?_
    exact if_pos rfl
  · ext n ⟨y, s⟩
    refine (hl n (j.app n y, s) (Or.inr (Or.inr ⟨y, rfl⟩))).trans ?_
    change (if s = v 1 n then f₁.app n (j.app n y) else f₀.app n (j.app n y)) = _
    split_ifs
    · exact (hagree n _ ⟨y, rfl⟩).symm
    · rfl

/-- **A span of trivial fibrations over `A` deforms the product with a fibrewise injective
object onto the embedded fibration.** -/
theorem exists_deformation_of_span {A Y X₀ Z V : SSet.{u}} (p : Y ⟶ A) (x₀ : X₀ ⟶ A)
    (u : Y ⟶ V) [Mono (CartesianMonoidalCategory.lift p u)]
    (hV : (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from V))
    (a : Z ⟶ Y) (b : Z ⟶ X₀) (ha : (MorphismProperty.monomorphisms SSet.{u}).rlp a)
    (hb : (MorphismProperty.monomorphisms SSet.{u}).rlp b) (hab : a ≫ p = b ≫ x₀) :
    ∃ (k : Y ⟶ X₀ ⊗ V) (r : X₀ ⊗ V ⟶ Y) (H : (X₀ ⊗ V) ⊗ Δ[1] ⟶ X₀ ⊗ V), Mono k ∧
      k ≫ fst _ _ ≫ x₀ = p ∧ k ≫ snd _ _ = u ∧
      SSet.ι₀ ≫ H = 𝟙 _ ∧ SSet.ι₁ ≫ H = r ≫ k ∧
      H ≫ fst _ _ ≫ x₀ = fst _ _ ≫ fst _ _ ≫ x₀ ∧ k ▷ Δ[1] ≫ H = fst _ _ ≫ k := by
  have := ha (⊥ : Y.Subcomplex).ι (inferInstanceAs (Mono (⊥ : Y.Subcomplex).ι))
  have hs₀ : CommSq (SSet.Subcomplex.isInitialBot.to Z) (⊥ : Y.Subcomplex).ι a (𝟙 Y) :=
    ⟨Subsingleton.elim _ _⟩
  let s := hs₀.lift
  have hs : s ≫ a = 𝟙 Y := hs₀.fac_right
  let k : Y ⟶ X₀ ⊗ V := CartesianMonoidalCategory.lift (s ≫ b) u
  have hkp : k ≫ fst _ _ ≫ x₀ = p := by
    simp [k, ← hab, reassoc_of% hs]
  have hk : Mono k := by
    have : Mono (k ≫ (x₀ ▷ V)) := by
      rw [show k ≫ x₀ ▷ V = CartesianMonoidalCategory.lift p u by
        ext1
        · simpa using hkp
        · simp [k]]
      infer_instance
    exact mono_of_mono k (x₀ ▷ V)
  have := hb k hk
  have hr₀ : CommSq s k b (fst X₀ V) := ⟨by simp [k]⟩
  let r₀ := hr₀.lift
  have hkr : k ≫ r₀ ≫ a = 𝟙 Y := by rw [hr₀.fac_left_assoc, hs]
  obtain ⟨G, hG₀, hG₁, hGa, hGk⟩ := exists_homotopy_of_rlp_monomorphisms ha k r₀
    (r₀ ≫ a ≫ s) (by rw [hr₀.fac_left, reassoc_of% hkr])
    (by simp only [Category.assoc, hs, Category.comp_id])
  obtain ⟨T, hT₀, hT₁, -, hTk⟩ := exists_homotopy_of_rlp_monomorphisms hV k (snd X₀ V)
    ((r₀ ≫ a) ≫ u) (by simp only [Category.assoc]; rw [reassoc_of% hkr]; simp [k])
    (terminal.hom_ext _ _)
  refine ⟨k, r₀ ≫ a, CartesianMonoidalCategory.lift (G ≫ b) T, hk, hkp, by simp [k], ?_, ?_,
    ?_, ?_⟩
  · rw [comp_lift, hT₀, reassoc_of% hG₀, hr₀.fac_right, lift_fst_snd]
  · rw [comp_lift, hT₁, reassoc_of% hG₁, comp_lift]
    simp only [Category.assoc]
  · have h : r₀ ≫ a ≫ p = fst X₀ V ≫ x₀ := by rw [hab, reassoc_of% hr₀.fac_right]
    rw [lift_fst_assoc, Category.assoc, ← hab]
    rw [reassoc_of% hGa, h]
  · rw [comp_lift, hTk, reassoc_of% hGk, hr₀.fac_left_assoc]
    ext1
    · simp [k]
    · simp [k]

end TangleGeneral
