import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.StronglyInitialExtension
import Canon.Lemmas.SSet.EdgeExtension.Prism

/-!
# Extending maps from `(Λ[1, 1] ⊗ X) ∪ (Δ[1] ⊗ A)` into a quasicategory

Such a map extends over `Δ[1] ⊗ X` when `A` has all vertices of `X` and the edge over the last
vertex of every nondegenerate simplex of `X` outside `A` is invertible.

## Main results

* `SSet.EdgeExtension.exists_lift_of_boundaries`: lifting skeleton by skeleton.
* `SSet.EdgeExtension.exists_extension`: the extension.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace SSet.EdgeExtension

open InfinityCat (boundaryVertex hornOneVertex horn_one_one_ι)

variable {X : SSet.{u}} {A : X.Subcomplex}

open relativeCellComplexOfMono in
/-- A lifting problem along the inclusion of a subcomplex with all vertices has a solution when
every problem on the boundary of a nondegenerate simplex outside it, with the vertices
prescribed by the subcomplex, has one. -/
theorem exists_lift_of_boundaries {E S : SSet.{u}} (p : E ⟶ S)
    (hA : ∀ w : X _⦋0⦌, w ∈ A.obj (op ⦋0⦌)) (f : (A : SSet.{u}) ⟶ E) (v : X ⟶ S)
    (hfv : f ≫ p = A.ι ≫ v)
    (hfill : ∀ (n : ℕ) (b : X _⦋n + 1⦌), b ∈ X.nonDegenerate (n + 1) →
      b ∉ A.obj (op ⦋n + 1⦌) → ∀ a : (∂Δ[n + 1] : SSet.{u}) ⟶ E,
        a ≫ p = ∂Δ[n + 1].ι ≫ yonedaEquiv.symm b ≫ v →
        (∀ i : Fin (n + 2), a.app _ (boundaryVertex n i) =
          f.app _ ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op b, hA _⟩) →
        ∃ τ : Δ[n + 1] ⟶ E, ∂Δ[n + 1].ι ≫ τ = a ∧ τ ≫ p = yonedaEquiv.symm b ≫ v) :
    ∃ F : X ⟶ E, A.ι ≫ F = f ∧ F ≫ p = v := by
  classical
  have hle : ∀ d, A ≤ skeletonOfMono A.ι d := fun d m b hb ↦
    (skeletonOfMono A.ι).monotone (Nat.zero_le d) m
      (by
        rw [skeletonOfMono_zero]
        exact ⟨⟨b, hb⟩, rfl⟩)
  have step : ∀ (d : ℕ) (g : (skeletonOfMono A.ι d : SSet.{u}) ⟶ E),
      Subcomplex.homOfLE (hle d) ≫ g = f → g ≫ p = (skeletonOfMono A.ι d).ι ≫ v →
        ∃ g' : (skeletonOfMono A.ι (d + 1) : SSet.{u}) ⟶ E, r A.ι d ≫ g' = g ∧
          g' ≫ p = (skeletonOfMono A.ι (d + 1)).ι ≫ v := by
    intro d g hg hgv
    have key : ∀ c : Cell A.ι d, ∃ τ : Δ[d] ⟶ E,
        ∂Δ[d].ι ≫ τ = c.ιSigmaBoundary ≫ t A.ι d ≫ g ∧ τ ≫ p = c.map ≫ v := by
      intro c
      obtain _ | n := d
      · exact absurd ⟨⟨c.simplex, hA _⟩, rfl⟩ c.notMem
      have hc : c.simplex ∉ A.obj (op ⦋n + 1⦌) := fun h ↦ c.notMem ⟨⟨c.simplex, h⟩, rfl⟩
      refine hfill n c.simplex c.nonDegenerate hc _ ?_ ?_
      · rw [Category.assoc, Category.assoc, hgv, Cell.ι_t_ι_eq_ι_l_b_ι_assoc]
        exact congrArg (fun φ => ∂Δ[n + 1].ι ≫ φ ≫ v) c.ι_b_ι
      · intro i
        have hv : (c.ιSigmaBoundary ≫ t A.ι (n + 1)).app _ (boundaryVertex n i) =
            (Subcomplex.homOfLE (hle (n + 1))).app _
              ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op c.simplex, hA _⟩ := by
          apply Subtype.ext
          have h := congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ X ↦
            φ.app (op ⦋0⦌) (boundaryVertex n i)) c.ι_t_ι_eq_ι_l_b_ι
          refine h.trans ?_
          rw [Cell.ι_b_ι]
          rfl
        exact (congrArg (g.app _) hv).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hg _)
            ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op c.simplex, hA _⟩)
    choose τ hτ₁ hτ₂ using key
    have hw : t A.ι d ≫ g = l A.ι d ≫ Limits.Sigma.desc τ :=
      Limits.Sigma.hom_ext _ _ fun c ↦ by
        rw [Cell.ι_l_assoc, Limits.Sigma.ι_desc, hτ₁ c]
    refine ⟨(isPushout A.ι d).desc g (Limits.Sigma.desc τ) hw,
      (isPushout A.ι d).inl_desc _ _ _, (isPushout A.ι d).hom_ext ?_ ?_⟩
    · rw [(isPushout A.ι d).inl_desc_assoc, hgv]
      rfl
    · rw [(isPushout A.ι d).inr_desc_assoc]
      refine Limits.Sigma.hom_ext _ _ fun c ↦ ?_
      rw [Limits.Sigma.ι_desc_assoc, hτ₂ c]
      exact (congrArg (· ≫ v) c.ι_b_ι).symm.trans (by simp only [Category.assoc])
  let G : ∀ d, {g : (skeletonOfMono A.ι d : SSet.{u}) ⟶ E //
      Subcomplex.homOfLE (hle d) ≫ g = f ∧ g ≫ p = (skeletonOfMono A.ι d).ι ≫ v} :=
    Nat.rec ⟨Subcomplex.homOfLE (show skeletonOfMono A.ι 0 ≤ A by
        rw [skeletonOfMono_zero]
        rintro m _ ⟨a, rfl⟩
        exact a.2) ≫ f, rfl, by rw [Category.assoc, hfv]; rfl⟩
      fun d g ↦ ⟨(step d g.1 g.2.1 g.2.2).choose, by
        refine (?_ : _ = _).trans g.2.1
        exact congrArg (Subcomplex.homOfLE (hle d) ≫ ·) (step d g.1 g.2.1 g.2.2).choose_spec.1,
        (step d g.1 g.2.1 g.2.2).choose_spec.2⟩
  have hsucc : ∀ d, r A.ι d ≫ (G (d + 1)).1 = (G d).1 := fun d ↦
    (step d (G d).1 (G d).2.1 (G d).2.2).choose_spec.1
  have hmono : ∀ (d e : ℕ) (h : d ≤ e),
      Subcomplex.homOfLE ((skeletonOfMono A.ι).monotone h) ≫ (G e).1 = (G d).1 := by
    intro d e h
    induction e, h using Nat.le_induction with
    | base => rfl
    | succ e h ih =>
      rw [← ih, ← hsucc e]
      rfl
  have hmem : ∀ (m : SimplexCategoryᵒᵖ) (b : X.obj m),
      b ∈ (skeletonOfMono A.ι (m.unop.len + 1)).obj m := fun m b ↦ by
    obtain ⟨⟨k⟩⟩ := m
    exact (skeletonOfMono_obj_eq_top A.ι (Nat.lt_succ_self k)).symm ▸ Set.mem_univ b
  have hkey : ∀ (m : SimplexCategoryᵒᵖ) (d : ℕ) (b : X.obj m)
      (hb : b ∈ (skeletonOfMono A.ι d).obj m),
      (G (m.unop.len + 1)).1.app m ⟨b, hmem m b⟩ = (G d).1.app m ⟨b, hb⟩ := by
    intro m d b hb
    rcases le_total d (m.unop.len + 1) with h | h
    · exact congrArg (fun φ ↦ φ.app m ⟨b, hb⟩) (hmono _ _ h)
    · exact (congrArg (fun φ ↦ φ.app m ⟨b, hmem m b⟩) (hmono _ _ h)).symm
  refine ⟨{ app := fun m ↦ ↾fun b ↦ (G (m.unop.len + 1)).1.app m ⟨b, hmem m b⟩
            naturality := fun m m' θ ↦ ?_ }, ?_, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    change (G (m'.unop.len + 1)).1.app m' ⟨X.map θ b, hmem m' _⟩ =
      E.map θ ((G (m.unop.len + 1)).1.app m ⟨b, hmem m b⟩)
    rw [hkey m' (m.unop.len + 1) _ ((skeletonOfMono A.ι _).map θ (hmem m b))]
    exact NatTrans.naturality_apply (G (m.unop.len + 1)).1 θ
      (⟨b, hmem m b⟩ : (skeletonOfMono A.ι (m.unop.len + 1) : SSet.{u}).obj m)
  · ext m a
    exact congrArg (fun φ ↦ φ.app m a) (G (m.unop.len + 1)).2.1
  · ext m a
    exact congrArg (fun φ ↦ φ.app m ⟨a, hmem m a⟩) (G (m.unop.len + 1)).2.2

/-- Evaluation of a curried map at a vertex: the uncurried map on `Δ[1] ⊗ {y}` depends only on
the image of `y`. -/
theorem lift_const_uncurry {Y K : SSet.{u}} (a : Y ⟶ (ihom Δ[1]).obj K) (y : Y _⦋0⦌) :
    lift (𝟙 Δ[1]) (SSet.const y) ≫ uncurry a =
      lift (𝟙 Δ[1]) (SSet.const (a.app _ y)) ≫ (ihom.ev Δ[1]).app K := by
  rw [uncurry_eq, lift_whiskerLeft_assoc, const_comp]

variable {K : SSet.{u}} [Quasicategory K]

/-- A map on `(Λ[1, 1] ⊗ X) ∪ (Δ[1] ⊗ A)` to a quasicategory extends over `Δ[1] ⊗ X`, if `A`
has all vertices and the edge over the last vertex of every nondegenerate simplex of `X` outside
`A` is invertible. -/
theorem exists_extension (hA : ∀ w : X _⦋0⦌, w ∈ A.obj (op ⦋0⦌))
    (g : (Subcomplex.unionProd Λ[1, 1] A : SSet.{u}) ⟶ K)
    (hedge : ∀ (n : ℕ) (b : X _⦋n + 1⦌), b ∈ X.nonDegenerate (n + 1) →
      b ∉ A.obj (op ⦋n + 1⦌) → ∀ x : (Subcomplex.unionProd Λ[1, 1] A : SSet.{u}) _⦋1⦌,
        stdSimplex.asOrderHom x.1.1 0 = 0 → stdSimplex.asOrderHom x.1.1 1 = 1 →
        x.1.2 = X.map (SimplexCategory.const ⦋1⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b →
          Nonempty (Edge.mk' (g.app _ x)).InvStruct) :
    ∃ φ : Δ[1] ⊗ X ⟶ K, (Subcomplex.unionProd Λ[1, 1] A).ι ≫ φ = g := by
  let one : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let ev₁ : (ihom Δ[1]).obj K ⟶ K := lift (SSet.const one) (𝟙 _) ≫ (ihom.ev Δ[1]).app K
  have hev : ∀ {Y : SSet.{u}} (a : Y ⟶ (ihom Δ[1]).obj K),
      a ≫ ev₁ = lift (SSet.const one) (𝟙 Y) ≫ uncurry a := fun {Y} a => by
    rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc, comp_lift,
      comp_const, Category.comp_id]
  let f : (A : SSet.{u}) ⟶ (ihom Δ[1]).obj K := curry (Subcomplex.unionProd.ι₁ _ _ ≫ g)
  let v : X ⟶ K := lift (SSet.const hornOneVertex) (𝟙 X) ≫ Subcomplex.unionProd.ι₂ _ _ ≫ g
  have hone : ∀ {Y : SSet.{u}}, (SSet.const hornOneVertex : Y ⟶ (Λ[1, 1] : SSet.{u})) ≫
      (Λ[1, 1] : Subcomplex.{u} _).ι = SSet.const one := fun {Y} => by rw [const_comp]; rfl
  have hfv : f ≫ ev₁ = A.ι ≫ v := by
    rw [hev, uncurry_curry]
    ext m w
    exact congrArg (g.app m) (Subtype.ext rfl)
  have hsnd : ∀ {Y : SSet.{u}}, (Λ[1, 1] : Subcomplex.{u} _).ι ▷ Y =
      snd _ _ ≫ lift (SSet.const one) (𝟙 Y) := fun {Y} => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [whiskerRight_fst, horn_one_one_ι, comp_const, Category.assoc, lift_fst, comp_const]
    · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  obtain ⟨F, hF, hFv⟩ := exists_lift_of_boundaries ev₁ hA f v hfv fun n b hb hbA a ha hvert => by
    let G : (start (n + 1) : SSet.{u}) ⟶ K :=
      (Subcomplex.unionProd.isPushout Λ[1, 1] ∂Δ[n + 1]).desc (uncurry a)
        (snd _ _ ≫ yonedaEquiv.symm b ≫ v) (by
          rw [whiskerLeft_snd_assoc, ← ha, hev, hsnd, Category.assoc])
    have hG₁ : Subcomplex.unionProd.ι₁ Λ[1, 1] ∂Δ[n + 1] ≫ G = uncurry a :=
      (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
    have hG₂ : Subcomplex.unionProd.ι₂ Λ[1, 1] ∂Δ[n + 1] ≫ G =
        snd _ _ ≫ yonedaEquiv.symm b ≫ v :=
      (Subcomplex.unionProd.isPushout _ _).inr_desc _ _ _
    obtain ⟨φ, hφ⟩ := exists_extension_prism G fun x hx₀ hx₁ hx₂ => by
      let w : (A : SSet.{u}) _⦋0⦌ :=
        ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b, hA _⟩
      let y := boundaryVertex.{u} n (Fin.last (n + 1))
      have hid : x.1.1 = yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := stdSimplex.ext _ _ fun l => by
        fin_cases l
        exacts [hx₀, hx₁]
      have hx : x = (Subcomplex.unionProd.ι₁ Λ[1, 1] ∂Δ[n + 1]).app _
          ((lift (𝟙 Δ[1]) (SSet.const y)).app _ (yonedaEquiv (𝟙 Δ[1]))) :=
        Subtype.ext (Prod.ext hid (stdSimplex.ext _ _ fun l => hx₂ l))
      let x' : (Subcomplex.unionProd Λ[1, 1] A : SSet.{u}) _⦋1⦌ :=
        (Subcomplex.unionProd.ι₁ Λ[1, 1] A).app _
          ((lift (𝟙 Δ[1]) (SSet.const w)).app _ (yonedaEquiv (𝟙 Δ[1])))
      have e : G.app _ x = g.app _ x' := by
        refine Eq.trans (b := (lift (𝟙 Δ[1]) (SSet.const (a.app _ y)) ≫
          (ihom.ev Δ[1]).app K).app _ (yonedaEquiv (𝟙 Δ[1]))) ?_ ?_
        · rw [← lift_const_uncurry, ← hG₁, hx]
          rfl
        · rw [hvert (Fin.last (n + 1))]
          refine (ConcreteCategory.congr_hom (NatTrans.congr_app
            (lift_const_uncurry f w) _) (yonedaEquiv (𝟙 Δ[1]))).symm.trans ?_
          rw [uncurry_curry]
          rfl
      rw [e]
      refine hedge n b hb hbA x' rfl rfl ?_
      change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (X.map _ b) = _
      rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
      rfl
    have hι₁ : Δ[1] ◁ (∂Δ[n + 1] : Subcomplex.{u} _).ι ≫ φ = uncurry a := by
      rw [← hG₁, ← hφ]
      rfl
    refine ⟨curry φ, ?_, ?_⟩
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      exact hι₁
    · rw [hev, uncurry_curry]
      have h := lift (SSet.const hornOneVertex) (𝟙 (Δ[n + 1] : SSet.{u})) ≫= hG₂
      rw [lift_snd_assoc, Category.id_comp, ← hφ] at h
      refine Eq.trans ?_ h
      ext m z
      exact congrArg (φ.app m) (Prod.ext rfl rfl)
  refine ⟨uncurry F, (Subcomplex.unionProd.isPushout Λ[1, 1] A).hom_ext ?_ ?_⟩
  · rw [← Category.assoc, Subcomplex.unionProd.ι₁_ι, ← uncurry_natural_left, hF, uncurry_curry]
  · rw [← Category.assoc, Subcomplex.unionProd.ι₂_ι, hsnd, Category.assoc, ← hev, hFv]
    change snd _ _ ≫ lift (SSet.const hornOneVertex) (𝟙 X) ≫ _ ≫ _ = _
    rw [← Category.assoc (snd _ _), comp_lift, comp_const, Category.comp_id,
      show lift (SSet.const hornOneVertex) (snd (Λ[1, 1] : SSet.{u}) X) = 𝟙 _ from
        CartesianMonoidalCategory.hom_ext _ _
          (by rw [lift_fst, Category.id_comp]; ext m z; exact (InfinityCat.horn_one_one_eq z.1).symm)
          (by rw [lift_snd, Category.id_comp]), Category.id_comp]

end SSet.EdgeExtension
