import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DiscreteFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Vertices
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion
import Canon.Other.Proofs.Lemmas.HigherCategory.ThinIndex
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Vertices of levelwise weak equivalences

A levelwise weak equivalence of discretely fibrant simplicial spaces is a weak equivalence on the
spaces of maps out of unions of faces of a simplex, as these take unions to fibre products. So
when the vertices of the source form a Kan complex those of the target form one too, and the map
of vertices is a weak equivalence.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon.SimplicialSpace

variable {N M : SimplicialSpace.{u}}

/-- A path of maps out of a shape which is constant on a part of it gives a homotopy of maps
into the vertices constant on that part. -/
theorem exists_homotopy_of_path {A : SSet.{u}} (hM : M.IsDiscretelyFibrant) {D : A.Subcomplex}
    (γ : (Δ[1] : SSet.{u}) ⟶ mapSpace (discreteSpace A) M)
    {u v : A ⟶ M.levelVertices} {w : (D : SSet.{u}) ⟶ M.levelVertices}
    (γ₀ : SSet.stdSimplex.δ (1 : Fin 2) ≫ γ = SSet.yonedaEquiv.symm (mapPoint u))
    (γ₁ : SSet.stdSimplex.δ (0 : Fin 2) ≫ γ = SSet.yonedaEquiv.symm (mapPoint v))
    (γD : γ ≫ mapSpace.precomp (discreteSpaceMap D.ι) M =
      SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm (mapPoint w)) :
    ∃ G : A ⊗ (Δ[1] : SSet.{u}) ⟶ M.levelVertices,
      SSet.ι₀ ≫ G = u ∧ SSet.ι₁ ≫ G = v ∧ D.ι ▷ Δ[1] ≫ G = fst _ _ ≫ w := by
  let B₀ : (A ⊗ (Δ[1] : SSet.{u})).Subcomplex := SSet.Subcomplex.range SSet.ι₀
  let B₁ : (A ⊗ (Δ[1] : SSet.{u})).Subcomplex :=
    SSet.Subcomplex.range SSet.ι₁ ⊔ SSet.Subcomplex.range (D.ι ▷ Δ[1])
  have mem : ∀ {p : SimplexCategoryᵒᵖ} (x : (A ⊗ (Δ[1] : SSet.{u})).obj p),
      x ∈ (B₀ ⊓ B₁).obj p → x.1 ∈ D.obj p := by
    rintro p x ⟨⟨a, rfl⟩, ⟨b, hb⟩ | ⟨⟨d, t⟩, hb⟩⟩
    · have := congrArg (fun x : A.obj p × (Δ[1] : SSet.{u}).obj p ↦
        SSet.stdSimplex.asOrderHom x.2 0) hb
      exact absurd this (fun h' ↦ Fin.zero_ne_one h'.symm)
    · exact (congrArg Prod.fst hb) ▸ d.2
  have sq : SSet.Subcomplex.BicartSq (B₀ ⊓ B₁) B₀ B₁ (B₀ ⊔ B₁) := ⟨rfl, rfl⟩
  let at_ (B : (A ⊗ (Δ[1] : SSet.{u})).Subcomplex)
      (g : (Δ[1] : SSet.{u}) ⟶ mapSpace (discreteSpace A) M) :=
    g ≫ mapSpace.precomp (discreteSpaceMap (B.ι ≫ fst _ _)) M
  have agree : at_ B₀ γ ≫
      mapSpace.precomp (discreteSpaceMap (SSet.Subcomplex.homOfLE sq.le₁₂)) M =
      at_ B₁ (SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (0 : Fin 2) ≫ γ) ≫
        mapSpace.precomp (discreteSpaceMap (SSet.Subcomplex.homOfLE sq.le₁₃)) M := by
    let g : ((B₀ ⊓ B₁ : (A ⊗ (Δ[1] : SSet.{u})).Subcomplex) : SSet.{u}) ⟶ (D : SSet.{u}) :=
      SSet.Subcomplex.lift ((B₀ ⊓ B₁).ι ≫ fst _ _) (by
        rintro p _ ⟨⟨x, hx⟩, rfl⟩
        exact mem x hx)
    have hg : ∀ (B : (A ⊗ (Δ[1] : SSet.{u})).Subcomplex) (hB : B₀ ⊓ B₁ ≤ B),
        mapSpace.precomp (discreteSpaceMap (B.ι ≫ fst _ _)) M ≫
          mapSpace.precomp (discreteSpaceMap (SSet.Subcomplex.homOfLE hB)) M =
        mapSpace.precomp (discreteSpaceMap D.ι) M ≫ mapSpace.precomp (discreteSpaceMap g) M :=
      fun B hB ↦ by
        rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp]
        rfl
    have hδ : SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (0 : Fin 2) ≫
        SSet.stdSimplex.σ (0 : Fin 1) = SSet.stdSimplex.σ (0 : Fin 1) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    simp only [at_, Category.assoc, hg]
    rw [reassoc_of% γD, reassoc_of% hδ]
  let P := (mapSpace.isPullback_precomp (isPushout_discreteSpaceMap sq.isPushout) M).lift _ _ agree
  have hP₀ : P ≫ mapSpace.precomp (discreteSpaceMap (SSet.Subcomplex.homOfLE sq.le₂₄)) M =
      at_ B₀ γ := IsPullback.lift_fst _ _ _ _
  have hP₁ : P ≫ mapSpace.precomp (discreteSpaceMap (SSet.Subcomplex.homOfLE sq.le₃₄)) M =
      at_ B₁ (SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (0 : Fin 2) ≫ γ) :=
    IsPullback.lift_snd _ _ _ _
  have := hM (B₀ ⊔ B₁).ι inferInstance
  let R := mapSpace.precomp (discreteSpaceMap (B₀ ⊔ B₁).ι) M
  let Y := SSet.yonedaEquiv.symm (mapPoint (X := M) ((fst A (Δ[1] : SSet.{u})) ≫ v))
  have hY : ∀ {B : (A ⊗ (Δ[1] : SSet.{u})).Subcomplex},
      Y ≫ mapSpace.precomp (discreteSpaceMap B.ι) M =
        (SSet.stdSimplex.δ (0 : Fin 2) ≫ γ) ≫
          mapSpace.precomp (discreteSpaceMap (B.ι ≫ fst _ _)) M := fun {B} ↦ by
    rw [γ₁]
    dsimp only [Y]
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, precomp_mapPoint, precomp_mapPoint]
    rfl
  have restr : ∀ {B C : (A ⊗ (Δ[1] : SSet.{u})).Subcomplex} (hBC : B ≤ C),
      mapSpace.precomp (discreteSpaceMap C.ι) M ≫
        mapSpace.precomp (discreteSpaceMap (SSet.Subcomplex.homOfLE hBC)) M =
      mapSpace.precomp (discreteSpaceMap B.ι) M := fun {B C} hBC ↦ by
    rw [← mapSpace.precomp_comp]
    rfl
  have hδ' : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.σ (0 : Fin 1) =
      𝟙 (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨y, -, hy⟩ := exists_lift_edgeHom R Y 0 P (by
    refine (mapSpace.isPullback_precomp (isPushout_discreteSpaceMap sq.isPushout) M).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hP₀, restr, hY, Category.assoc]
    · rw [Category.assoc, Category.assoc, hP₁, restr, hY, Category.assoc]
      simp only [at_, Category.assoc, reassoc_of% hδ'])
  obtain ⟨H, hH⟩ := mapPoint_bijective.2
    (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ y))
  have key : ∀ {W : SSet.{u}} (g : W ⟶ A ⊗ (Δ[1] : SSet.{u})) (s : W ⟶ M.levelVertices)
      {B : (A ⊗ (Δ[1] : SSet.{u})).Subcomplex} (hB : B ≤ B₀ ⊔ B₁) (g' : W ⟶ (B : SSet.{u})),
      g' ≫ B.ι = g →
      (SSet.stdSimplex.δ (1 : Fin 2) ≫
        P ≫ mapSpace.precomp (discreteSpaceMap (SSet.Subcomplex.homOfLE hB)) M) ≫
        mapSpace.precomp (discreteSpaceMap g') M = SSet.yonedaEquiv.symm (mapPoint s) →
      g ≫ H = s := by
    intro W g s B hB g' hg' e
    refine mapPoint_bijective.1 (SSet.yonedaEquiv.symm.injective ?_)
    rw [← precomp_mapPoint, hH, ← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, ← e, ← hy]
    simp only [Category.assoc, R]
    rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp]
    refine congrArg (fun φ ↦ _ ≫ _ ≫ mapSpace.precomp φ M) ?_
    rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp]
    simp only [Category.assoc, SSet.Subcomplex.homOfLE_ι, hg']
  refine ⟨H, key SSet.ι₀ u le_sup_left (SSet.Subcomplex.toRange _) rfl ?_,
    key SSet.ι₁ v le_sup_right
      (SSet.Subcomplex.lift SSet.ι₁ (by
        rintro p _ ⟨x, rfl⟩; exact Or.inl ⟨x, rfl⟩)) rfl ?_,
    key (D.ι ▷ Δ[1]) _ le_sup_right
      (SSet.Subcomplex.lift (D.ι ▷ Δ[1]) (by
        rintro p _ ⟨x, rfl⟩; exact Or.inr ⟨x, rfl⟩)) rfl ?_⟩
  · rw [hP₀]
    simp only [at_, Category.assoc, ← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]
    rw [← Category.assoc, γ₀, SSet.yonedaEquiv_symm_comp, precomp_mapPoint]
    congr 2
  · rw [hP₁]
    simp only [at_, Category.assoc, ← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, Category.assoc _ _ γ, γ₁]
    rw [show SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u})
      from SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp,
      SSet.yonedaEquiv_symm_comp, precomp_mapPoint]
    congr 2
  · rw [hP₁]
    simp only [at_, Category.assoc, ← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]
    change SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.σ (0 : Fin 1) ≫
      SSet.stdSimplex.δ (0 : Fin 2) ≫ γ ≫
        mapSpace.precomp (discreteSpaceMap (fst (D : SSet.{u}) (Δ[1] : SSet.{u}) ≫ D.ι)) M = _
    rw [show discreteSpaceMap (fst (D : SSet.{u}) (Δ[1] : SSet.{u}) ≫ D.ι) =
      discreteSpaceMap (fst _ _) ≫ discreteSpaceMap D.ι from Functor.whiskerRight_comp _ _ _,
      mapSpace.precomp_comp, reassoc_of% γD]
    have e : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.σ (0 : Fin 1) ≫
        SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [reassoc_of% e, SSet.yonedaEquiv_symm_comp, precomp_mapPoint]

/-- If a map over a fibration is a weak equivalence to the pullback, every point of the target
with a lift of its image is reached, up to a path in the fibre, from a point over it. -/
theorem exists_path_of_pullback {X Y Z W : SSet.{u}} [SSet.KanComplex Y] {a : X ⟶ Z} {q : X ⟶ Y}
    {r : Z ⟶ W} {b : Y ⟶ W} (sq : a ≫ r = q ≫ b) [Fibration q] [Fibration r]
    (hΦ : IsWeakEquivalence (pullback.lift a q sq)) (y : (Δ[0] : SSet.{u}) ⟶ Y)
    (z : (Δ[0] : SSet.{u}) ⟶ Z) (hz : z ≫ r = y ≫ b) :
    ∃ (x : (Δ[0] : SSet.{u}) ⟶ X) (γ : (Δ[1] : SSet.{u}) ⟶ Z), x ≫ q = y ∧
      SSet.stdSimplex.δ (1 : Fin 2) ≫ γ = z ∧ SSet.stdSimplex.δ (0 : Fin 2) ≫ γ = x ≫ a ∧
      γ ≫ r = SSet.stdSimplex.σ (0 : Fin 1) ≫ y ≫ b := by
  let p := pullback.snd r b
  have : Fibration p := fibration_pullback_snd _ _
  have := kanComplex_point
  have hfib := IsWeakEquivalence.pullback_map_left (f := q) (f' := p) hΦ (pullback.lift_snd _ _ _) y
  let t : (Δ[0] : SSet.{u}) ⟶ pullback p y := pullback.lift (pullback.lift z y hz) (𝟙 _)
    (by rw [pullback.lift_snd, Category.id_comp])
  obtain ⟨c, hc⟩ := hfib.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv t))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  have : SSet.KanComplex (pullback p y) := by
    have := fibration_pullback_snd p y
    exact isFibrant_of_fibration (pullback.snd p y)
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq hc.symm
  let ε : (Δ[1] : SSet.{u}) ⟶ pullback p y := SSet.yonedaEquiv.symm e.edge
  let φ' : (Δ[0] : SSet.{u}) ⟶ pullback q y := SSet.yonedaEquiv.symm φ
  have hφ : φ' ≫ pullback.snd q y = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨φ' ≫ pullback.fst q y, ε ≫ pullback.fst p y ≫ pullback.fst r b, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% hφ]
  · rw [← Category.assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
      Equiv.symm_apply_apply, pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [← Category.assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
      ← SSet.yonedaEquiv_symm_comp]
    simp only [pullback.map, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst]
    rfl
  · rw [Category.assoc, Category.assoc, pullback.condition,
      ← Category.assoc (pullback.fst p y), pullback.condition, Category.assoc, ← Category.assoc ε]
    congr 1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

variable {h : N ⟶ M} (hN : N.IsDiscretelyFibrant) (hM : M.IsDiscretelyFibrant)
  (hh : IsLevelwiseWeakEquivalence h)

include hN hM hh

/-- A levelwise weak equivalence is one on maps out of unions of faces. -/
theorem isWeakEquivalence_discretePostcomp_faces {n : ℕ} :
    ∀ (c : ℕ) (F : Finset (Finset (Fin (n + 1)))), F.card ≤ c →
      IsWeakEquivalence (discretePostcomp h
        ((F.sup SSet.stdSimplex.face : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u})) := by
  have std : ∀ a : SimplexCategory,
      IsWeakEquivalence (discretePostcomp h (SSet.stdSimplex.obj a)) := fun a ↦ by
    refine (IsWeakEquivalence.comp_iff_left
      (IsWeakEquivalence.of_isIso (evalStd a M).hom)).1 ?_
    change IsWeakEquivalence ((evalStd a N).hom ≫ h.app (op a))
    exact (IsWeakEquivalence.of_isIso _).comp (hh _)
  have key : ∀ T : Finset (Fin (n + 1)), T.Nonempty → IsWeakEquivalence (discretePostcomp h
      ((SSet.stdSimplex.face T : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u})) := fun T hT ↦ by
    obtain ⟨l, hl⟩ : ∃ l, T.card = l + 1 := ⟨T.card - 1, by have := hT.card_pos; omega⟩
    let e := SSet.stdSimplex.isoOfRepresentableBy
      (SSet.stdSimplex.faceRepresentableBy T l (T.orderIsoOfFin hl))
    have iso : ∀ X : SimplicialSpace.{u},
        IsIso (mapSpace.precomp (discreteSpaceMap e.inv) X) := fun X ↦
      ⟨mapSpace.precomp (discreteSpaceMap e.hom) X, by
        rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]; simp, by
        rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]; simp⟩
    have := iso N
    have := iso M
    refine (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso
      (mapSpace.precomp (discreteSpaceMap e.inv) N))).1 ?_
    rw [← discretePostcomp_precomp]
    exact (std _).comp (.of_isIso _)
  have bot : ∀ A : (Δ[n] : SSet.{u}).Subcomplex, A = ⊥ →
      IsWeakEquivalence (discretePostcomp h (A : SSet.{u})) := by
    rintro A rfl
    have sub : ∀ (X : SimplicialSpace.{u}) l, Subsingleton ((mapSpace (discreteSpace
        ((⊥ : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u})) X).obj l) := fun X l ↦
      ⟨fun u v ↦ NatTrans.ext (funext fun p ↦ SSet.hom_ext fun q ↦ by
        ext ⟨⟨x, hx⟩, y⟩; exact hx.elim)⟩
    have := sub N
    have := sub M
    exact .of_unique _ fun l ↦ ⟨((mapSpace _ N).map (SimplexCategory.const l.unop ⦋0⦌ 0).op)
      (mapPoint (SSet.Subcomplex.isInitialBot.to N.levelVertices))⟩
  intro c
  induction c with
  | zero =>
    intro F hF
    refine bot _ ?_
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hF), Finset.sup_empty]
  | succ c ih =>
    intro F hF
    rcases F.eq_empty_or_nonempty with rfl | ⟨T, hT⟩
    · exact bot _ Finset.sup_empty
    obtain ⟨F, hTF, rfl⟩ : ∃ F', T ∉ F' ∧ insert T F' = F :=
      ⟨F.erase T, Finset.notMem_erase _ _, Finset.insert_erase hT⟩
    rw [Finset.card_insert_of_notMem hTF] at hF
    let A : (Δ[n] : SSet.{u}).Subcomplex := F.sup SSet.stdSimplex.face
    let B : (Δ[n] : SSet.{u}).Subcomplex := SSet.stdSimplex.face T
    have hI : B ⊓ A = (F.image (T ⊓ ·)).sup SSet.stdSimplex.face := by
      rw [Finset.sup_image, Finset.apply_sup_eq_sup_comp (B ⊓ ·) ?_ (inf_bot_eq _)]
      · exact Finset.sup_congr rfl fun i _ ↦ SSet.stdSimplex.face_inter_face _ _
      · intro C D
        ext d x
        exact and_or_left
    have hA : IsWeakEquivalence (discretePostcomp h (A : SSet.{u})) := ih F (by omega)
    have hAB : IsWeakEquivalence (discretePostcomp h ((B ⊓ A : (Δ[n] : SSet.{u}).Subcomplex) :
        SSet.{u})) := by
      rw [hI]
      exact ih _ (Finset.card_image_le.trans (by omega))
    have hB : IsWeakEquivalence (discretePostcomp h (B : SSet.{u})) := by
      rcases T.eq_empty_or_nonempty with rfl | hT'
      · refine bot _ (le_bot_iff.1 fun ⟨d⟩ x hx ↦ ?_)
        exact absurd ((SSet.stdSimplex.mem_face_iff _ _).1 hx 0) (Finset.notMem_empty _)
      · exact key T hT'
    rw [Finset.sup_insert]
    have sq : SSet.Subcomplex.BicartSq (B ⊓ A) B A (B ⊔ A) := ⟨rfl, rfl⟩
    have pN := mapSpace.isPullback_precomp (isPushout_discreteSpaceMap sq.isPushout) N
    have pM := mapSpace.isPullback_precomp (isPushout_discreteSpaceMap sq.isPushout) M
    have := hN (SSet.Subcomplex.homOfLE sq.le₁₂) inferInstance
    have := hM (SSet.Subcomplex.homOfLE sq.le₁₂) inferInstance
    have := hN.kanComplex_mapSpace ((B ⊓ A : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u})
    have := hN.kanComplex_mapSpace (A : SSet.{u})
    have := hM.kanComplex_mapSpace ((B ⊓ A : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u})
    have := hM.kanComplex_mapSpace (A : SSet.{u})
    have w₁ := discretePostcomp_precomp h (SSet.Subcomplex.homOfLE sq.le₁₂)
    have w₂ := discretePostcomp_precomp h (SSet.Subcomplex.homOfLE sq.le₁₃)
    have hp := IsWeakEquivalence.pullback_map w₁.symm w₂.symm hB hA hAB
    have e : discretePostcomp h ((B ⊔ A : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) ≫
        pM.isoPullback.hom = pN.isoPullback.hom ≫ pullback.map _ _ _ _ _ _ _ w₁.symm w₂.symm := by
      apply pullback.hom_ext <;> simp only [pullback.map, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd,
        IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc] <;>
        exact discretePostcomp_precomp h _
    refine (IsWeakEquivalence.comp_iff_left
      (IsWeakEquivalence.of_isIso pM.isoPullback.hom)).1 ?_
    rw [e]
    exact (IsWeakEquivalence.of_isIso _).comp hp

variable [SSet.KanComplex N.levelVertices]

/-- If the vertices of the source form a Kan complex, so do those of the target. -/
theorem kanComplex_levelVertices_of_levelwise : SSet.KanComplex M.levelVertices := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let Λ : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, i]
  have hΛ : Λ = ((Finset.univ.erase i).image fun j ↦ ({j}ᶜ : Finset (Fin (n + 2)))).sup
      SSet.stdSimplex.face := by
    rw [Finset.sup_image]
    refine le_antisymm ?_ (Finset.sup_le fun j hj ↦ ?_)
    · simp only [Λ, SSet.horn_eq_iSup]
      exact iSup_le fun j ↦ Finset.le_sup (f := SSet.stdSimplex.face ∘ fun j ↦ ({j}ᶜ : Finset _))
        (Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩)
    · simp only [Λ, SSet.horn_eq_iSup]
      exact le_iSup_of_le ⟨j, Finset.ne_of_mem_erase hj⟩ le_rfl
  have hc : IsWeakEquivalence (discretePostcomp h (Λ : SSet.{u})) := by
    rw [hΛ]
    exact isWeakEquivalence_discretePostcomp_faces hN hM hh _ _ le_rfl
  obtain ⟨c, hc'⟩ := hc.bijective_mapπ₀.2 (SSet.π₀.mk (mapPoint hf.desc))
  obtain ⟨z, rfl⟩ := c.mk_surjective
  obtain ⟨u, rfl⟩ := mapPoint_bijective.2 z
  rw [SSet.mapπ₀_mk, postcomp_mapPoint] at hc'
  obtain ⟨U, hU⟩ := SSet.KanComplex.hornFilling u
  have := hM Λ.ι inferInstance
  have := hM.kanComplex_mapSpace (Λ : SSet.{u})
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq hc'
  obtain ⟨y, -, hy⟩ := exists_lift_edge (mapSpace.precomp (discreteSpaceMap Λ.ι) M)
    (mapPoint (U ≫ levelVerticesMap h)) 1 e.edge
    (e.src_eq.trans (by rw [precomp_mapPoint, ← Category.assoc, ← hU]))
  obtain ⟨v, hv⟩ := mapPoint_bijective.2
    (((mapSpace (discreteSpace (Δ[n + 1] : SSet.{u})) M)).δ 0 y)
  have hv' : Λ.ι ≫ v = hf.desc := mapPoint_bijective.1 (by
    rw [← precomp_mapPoint, hv, ← e.tgt_eq, ← hy]
    exact NatTrans.naturality_apply (mapSpace.precomp (discreteSpaceMap Λ.ι) M) _ y)
  exact ⟨v, fun j hj ↦ by rw [← SSet.horn.ι_ι_assoc i j hj, hv', hf.ι_desc]⟩

/-- A levelwise weak equivalence is one on vertices. -/
theorem isWeakEquivalence_levelVerticesMap : IsWeakEquivalence (levelVerticesMap h) := by
  have := kanComplex_levelVertices_of_levelwise hN hM hh
  refine isWeakEquivalence_of_deformed_lifts (levelVerticesMap h) (fst _ _) (fst _ _)
    (SSet.ι₀_fst _) (SSet.ι₀_fst _) (CartesianMonoidalCategory.whiskerRight_fst _ _)
    fun l σ τ hστ ↦ ?_
  let D : (Δ[l] : SSet.{u}).Subcomplex := ∂Δ[l]
  have hD : D = (Finset.univ.image fun j ↦ ({j}ᶜ : Finset (Fin (l + 1)))).sup
      SSet.stdSimplex.face := by
    refine (SSet.boundary_eq_iSup l).trans ?_
    rw [Finset.sup_image, Finset.sup_eq_iSup]
    simp
  have hc : IsWeakEquivalence (discretePostcomp h (D : SSet.{u})) := by
    rw [hD]
    exact isWeakEquivalence_discretePostcomp_faces hN hM hh _ _ le_rfl
  let r := mapSpace.precomp (discreteSpaceMap D.ι) M
  let q := mapSpace.precomp (discreteSpaceMap D.ι) N
  have : Fibration r := hM D.ι inferInstance
  have : Fibration q := hN D.ι inferInstance
  have := hM.kanComplex_mapSpace (D : SSet.{u})
  have := hN.kanComplex_mapSpace (D : SSet.{u})
  have hΦ : IsWeakEquivalence
      (pullback.lift (discretePostcomp h _) q (discretePostcomp_precomp h D.ι)) := by
    refine (IsWeakEquivalence.comp_iff_left
      (IsWeakEquivalence.of_isPullback hc (p := r) (IsPullback.of_hasPullback _ _))).1 ?_
    rw [pullback.lift_fst]
    refine (IsWeakEquivalence.comp_iff_left
      (IsWeakEquivalence.of_isIso (evalStd ⦋l⦌ M).hom)).1 ?_
    change IsWeakEquivalence ((evalStd ⦋l⦌ N).hom ≫ h.app (op ⦋l⦌))
    exact (IsWeakEquivalence.of_isIso _).comp (hh _)
  obtain ⟨x, γ, hx, γ₀, γ₁, γD⟩ := exists_path_of_pullback (discretePostcomp_precomp h D.ι)
    hΦ (SSet.yonedaEquiv.symm (mapPoint σ)) (SSet.yonedaEquiv.symm (mapPoint τ))
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, postcomp_mapPoint,
      precomp_mapPoint]; exact congrArg (SSet.yonedaEquiv.symm ∘ mapPoint) hστ.symm)
  obtain ⟨z, rfl⟩ : ∃ z, SSet.yonedaEquiv.symm z = x := ⟨_, Equiv.symm_apply_apply _ _⟩
  obtain ⟨L, rfl⟩ := mapPoint_bijective.2 z
  have hLσ : D.ι ≫ L = σ := by
    rw [SSet.yonedaEquiv_symm_comp, precomp_mapPoint] at hx
    exact mapPoint_bijective.1 (SSet.yonedaEquiv.symm.injective hx)
  rw [SSet.yonedaEquiv_symm_comp, postcomp_mapPoint] at γ₁
  rw [SSet.yonedaEquiv_symm_comp, postcomp_mapPoint] at γD
  obtain ⟨G, hG₀, hG₁, hG⟩ := exists_homotopy_of_path hM (D := D) γ γ₀ γ₁ γD
  exact ⟨L, G, fst _ _ ≫ σ, by rw [SSet.ι₁_fst, Category.comp_id, SSet.ι₀_fst_assoc],
    by rw [SSet.ι₁_fst_assoc, hLσ],
    by rw [SSet.ι₁_fst, Category.comp_id, hG₀], hG₁, hG.trans (Category.assoc _ _ _).symm⟩

end Canon.SimplicialSpace
