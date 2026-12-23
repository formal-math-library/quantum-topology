import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSource
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power

/-!
# Collapses of the simplices of a Segal space

In a discretely fibrant Segal space a simplex is, up to homotopy, determined by its two halves.
Consequently, if an idempotent endomorphism, or the collapse onto the first vertex of a complete
Segal space, fixes the components of both halves of a family of simplices, it fixes those of the
simplices.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {A T X Y : SSet.{u}}

/-- Maps into a union of components are homotopic when their composites with the inclusion
are. -/
theorem isHomotopic_of_comp_ι [SSet.KanComplex X] {S : Set (SSet.π₀ X)}
    {u v : A ⟶ (componentsSubcomplex X S : SSet)}
    (h : IsHomotopic (u ≫ (componentsSubcomplex X S).ι) (v ≫ (componentsSubcomplex X S).ι)) :
    IsHomotopic u v := by
  obtain ⟨H, h₀, h₁⟩ := h.exists_homotopy
  refine IsHomotopic.of_homotopy (componentsLift S H fun x ↦ ?_) ?_ ?_
  · rw [π₀_mk_homotopy, h₀]
    exact π₀_mk_mem_of_componentsSubcomplex S (u.app _ x.1)
  · rw [← cancel_mono (componentsSubcomplex X S).ι, Category.assoc, componentsLift_ι, h₀]
  · rw [← cancel_mono (componentsSubcomplex X S).ι, Category.assoc, componentsLift_ι, h₁]

/-- A weak equivalence of Kan complexes reflects homotopy of maps into it. -/
theorem IsWeakEquivalence.isHomotopic_of_postcomp [SSet.KanComplex X] [SSet.KanComplex Y]
    {f : X ⟶ Y} (hf : IsWeakEquivalence f) {u v : A ⟶ X} (h : IsHomotopic (u ≫ f) (v ≫ f)) :
    IsHomotopic u v := by
  obtain ⟨g, hg, -⟩ := hf.exists_homotopy_inverse
  have key : ∀ w : A ⟶ X, IsHomotopic w ((w ≫ f) ≫ g) := fun w ↦
    (IsHomotopic.of_eq (Category.comp_id w).symm).trans
      ((hg.precomp w).symm.trans (IsHomotopic.of_eq (Category.assoc _ _ _).symm))
  exact (key u).trans ((h.postcomp g).trans (key v).symm)

/-- If a map followed by a monomorphism is a fibration, so is the map. -/
theorem fibration_of_comp_mono {f : A ⟶ T} {i : T ⟶ X} [Mono i] (h : Fibration (f ≫ i)) :
    Fibration f := by
  rw [SSet.modelCategoryQuillen.fibration_iff] at h ⊢
  intro B L j hj
  have := h j hj
  refine ⟨fun {u v} w ↦ ?_⟩
  have sq : CommSq u j (f ≫ i) (v ≫ i) := ⟨by rw [← Category.assoc, w.w, Category.assoc]⟩
  exact CommSq.HasLift.mk' ⟨sq.lift, sq.fac_left,
    (cancel_mono i).1 (by rw [Category.assoc, sq.fac_right])⟩

namespace SimplicialSpace

variable {X : SimplicialSpace.{u}} {Wm Wl W₀ T : SSet.{u}}

/-- A family of simplices of a Segal space whose two halves lie in unions of components is, on
spines, homotopic to one coming from any weakly equivalent cospan. -/
theorem IsDiscretelyFibrant.exists_isHomotopic_spineMap (hF : X.IsDiscretelyFibrant)
    (hK : ∀ a, SSet.KanComplex (X.obj a)) {m l : ℕ} [SSet.KanComplex Wm] [SSet.KanComplex Wl]
    [SSet.KanComplex W₀] {a : Wm ⟶ W₀} {b : Wl ⟶ W₀} [Fibration a] {sm : Wm ⟶ X _⦋m⦌}
    {sl : Wl ⟶ X _⦋l⦌} {s₀ : W₀ ⟶ X _⦋0⦌}
    (wa : a ≫ s₀ = sm ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
    (wb : b ≫ s₀ = sl ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op)
    {Sm : Set (SSet.π₀ (X _⦋m⦌))} {Sl : Set (SSet.π₀ (X _⦋l⦌))}
    {S₀ : Set (SSet.π₀ (X _⦋0⦌))}
    (hSm : ∀ c ∈ Sm,
      SSet.mapπ₀ (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op) c ∈ S₀)
    (hSl : ∀ c ∈ Sl, SSet.mapπ₀ (X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op) c ∈ S₀)
    {hm : ∀ x, SSet.π₀.mk (sm.app (op ⦋0⦌) x) ∈ Sm}
    {hl : ∀ x, SSet.π₀.mk (sl.app (op ⦋0⦌) x) ∈ Sl}
    {h₀ : ∀ x, SSet.π₀.mk (s₀.app (op ⦋0⦌) x) ∈ S₀}
    (em : IsWeakEquivalence (componentsLift Sm sm hm))
    (el : IsWeakEquivalence (componentsLift Sl sl hl))
    (e₀ : IsWeakEquivalence (componentsLift S₀ s₀ h₀)) (u : T ⟶ X _⦋m + l⦌)
    (hu : ∀ x, SSet.π₀.mk ((u ≫ X.map (frontIncl m l).op).app (op ⦋0⦌) x) ∈ Sm)
    (hu' : ∀ x, SSet.π₀.mk ((u ≫ X.map (backIncl m l).op).app (op ⦋0⦌) x) ∈ Sl) :
    ∃ w : T ⟶ pullback a b,
      IsHomotopic (u ≫ spineMap X m l) (w ≫ pullback.map _ _ _ _ sm sl s₀ wa wb) := by
  have := hK
  let f := X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
  let g := X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op
  let ιm := (componentsSubcomplex _ Sm).ι
  let ιl := (componentsSubcomplex _ Sl).ι
  let ι₀ := (componentsSubcomplex _ S₀).ι
  have mem : ∀ {a : SimplexCategoryᵒᵖ} {F : SSet.{u}} (φ : X.obj a ⟶ F)
      (S : Set (SSet.π₀ (X.obj a))) (S' : Set (SSet.π₀ F)),
      (∀ c ∈ S, SSet.mapπ₀ φ c ∈ S') → ∀ x, SSet.π₀.mk
        (((componentsSubcomplex _ S).ι ≫ φ).app (op ⦋0⦌) x) ∈ S' := fun φ S S' h x ↦ by
    have := h _ (π₀_mk_mem_of_componentsSubcomplex S x)
    rwa [SSet.mapπ₀_mk] at this
  let f' := componentsLift S₀ (ιm ≫ f) (mem f Sm S₀ hSm)
  let g' := componentsLift S₀ (ιl ≫ g) (mem g Sl S₀ hSl)
  have hιm : Fibration ιm := fibration_componentsSubcomplex_ι _ Sm
  have : Fibration f := hF.fibration_vertex m (Fin.last m)
  have : Fibration f' := fibration_of_comp_mono (i := ι₀) (by
    rw [componentsLift_ι]
    infer_instance)
  have := fibration_componentsSubcomplex_ι _ Sl
  have := fibration_componentsSubcomplex_ι _ S₀
  have : SSet.KanComplex (componentsSubcomplex _ Sl : SSet) := isFibrant_of_fibration ιl
  have : SSet.KanComplex (componentsSubcomplex _ S₀ : SSet) := isFibrant_of_fibration ι₀
  have := fibration_pullback_snd a b
  have := fibration_pullback_snd f' g'
  have : SSet.KanComplex (pullback a b) := isFibrant_of_fibration (pullback.snd a b)
  have : SSet.KanComplex (pullback f' g') := isFibrant_of_fibration (pullback.snd f' g')
  have wa' : a ≫ componentsLift S₀ s₀ h₀ = componentsLift Sm sm hm ≫ f' := by
    rw [← cancel_mono ι₀]
    simp only [Category.assoc, f', componentsLift_ι, componentsLift_ι_assoc, ι₀, ιm]
    exact wa
  have wb' : b ≫ componentsLift S₀ s₀ h₀ = componentsLift Sl sl hl ≫ g' := by
    rw [← cancel_mono ι₀]
    simp only [Category.assoc, g', componentsLift_ι, componentsLift_ι_assoc, ι₀, ιl]
    exact wb
  let φ := pullback.map a b f' g' _ _ _ wa' wb'
  have hφ : IsWeakEquivalence φ := IsWeakEquivalence.pullback_map wa' wb' em el e₀
  obtain ⟨r, -, hr⟩ := hφ.exists_homotopy_inverse
  let p : T ⟶ pullback f' g' := pullback.lift (componentsLift Sm _ hu) (componentsLift Sl _ hu') (by
    rw [← cancel_mono ι₀]
    simp only [Category.assoc, f', g', componentsLift_ι, componentsLift_ι_assoc, ι₀, ιm, ιl, f, g,
      X.map_frontIncl_last m l])
  let j : pullback f' g' ⟶ pullback f g := pullback.map f' g' f g ιm ιl ι₀
    (componentsLift_ι _ _ _) (componentsLift_ι _ _ _)
  have hp : p ≫ j = u ≫ spineMap X m l := by
    apply pullback.hom_ext <;>
      simp only [p, j, pairMap, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, ιm, ιl, componentsLift_ι, f, g]
  have hj : φ ≫ j = pullback.map _ _ _ _ sm sl s₀ wa wb := by
    apply pullback.hom_ext <;>
      simp only [φ, j, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, ιm, ιl, componentsLift_ι, f, g]
  refine ⟨p ≫ r, ?_⟩
  rw [← hp, ← hj]
  exact ((IsHomotopic.of_eq (Category.comp_id p).symm).trans (hr.precomp p).symm).postcomp j
    |>.trans (IsHomotopic.of_eq (by simp only [Category.assoc]))

/-- The fibre product of two spaces of simplices over the vertices is a Kan complex. -/
theorem IsDiscretelyFibrant.kanComplex_spine (hF : X.IsDiscretelyFibrant)
    (hK : ∀ a, SSet.KanComplex (X.obj a)) (m l : ℕ) :
    SSet.KanComplex (pullback (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op)) := by
  have := hF.fibration_vertex m (Fin.last m)
  have := hK (op ⦋l⦌)
  have := fibration_pullback_snd (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
    (X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op)
  exact isFibrant_of_fibration (pullback.snd (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
    (X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op))

/-- The spines of a discretely fibrant Segal space are weak equivalences. -/
theorem IsDiscretelyFibrant.isWeakEquivalence_spineMap (hF : X.IsDiscretelyFibrant)
    (hS : X.IsSegalSpace) (m l : ℕ) : IsWeakEquivalence (spineMap X m l) :=
  .of_rlp ((hF.isHomotopyPullback_iff hS.isKan m l).1 (hS.segal m l))

/-- An idempotent endomorphism of a Segal space, homotopic to the identity where it fixes
components, fixes a simplex when it fixes its two halves. -/
theorem IsDiscretelyFibrant.mapπ₀_app_eq_of_halves (hF : X.IsDiscretelyFibrant)
    (hS : X.IsSegalSpace) (E : X ⟶ X) (hE : E ≫ E = E)
    (hh : ∀ (a : SimplexCategory) {T : SSet.{u}} (u : T ⟶ X.obj (op a)),
      (∀ x, SSet.mapπ₀ (E.app (op a)) (SSet.π₀.mk (u.app (op ⦋0⦌) x)) =
        SSet.π₀.mk (u.app _ x)) → IsHomotopic u (u ≫ E.app (op a)))
    {m l : ℕ} (u : T ⟶ X _⦋m + l⦌)
    (hf : ∀ x, SSet.mapπ₀ (E.app (op ⦋m⦌))
      (SSet.π₀.mk ((u ≫ X.map (frontIncl m l).op).app (op ⦋0⦌) x)) =
        SSet.π₀.mk ((u ≫ X.map (frontIncl m l).op).app _ x))
    (hb : ∀ x, SSet.mapπ₀ (E.app (op ⦋l⦌))
      (SSet.π₀.mk ((u ≫ X.map (backIncl m l).op).app (op ⦋0⦌) x)) =
        SSet.π₀.mk ((u ≫ X.map (backIncl m l).op).app _ x)) (x : T _⦋0⦌) :
    SSet.mapπ₀ (E.app (op ⦋m + l⦌)) (SSet.π₀.mk (u.app _ x)) = SSet.π₀.mk (u.app _ x) := by
  have hK := hS.isKan
  let Sx : ∀ a : SimplexCategory, Set (SSet.π₀ (X.obj (op a))) := fun a ↦
    {c | SSet.mapπ₀ (E.app (op a)) c = c}
  let ι : ∀ a, (componentsSubcomplex _ (Sx a) : SSet) ⟶ X.obj (op a) := fun a ↦
    (componentsSubcomplex _ (Sx a)).ι
  have : ∀ a, SSet.KanComplex (componentsSubcomplex _ (Sx a) : SSet) := fun a ↦
    have := fibration_componentsSubcomplex_ι (X.obj (op a)) (Sx a)
    isFibrant_of_fibration (ι a)
  have hidem : ∀ a, E.app a ≫ E.app a = E.app a := fun a ↦ by rw [← NatTrans.comp_app, hE]
  have hιE : ∀ a, IsHomotopic (ι a) (ι a ≫ E.app (op a)) := fun a ↦
    hh a (ι a) (π₀_mk_mem_of_componentsSubcomplex (Sx a))
  have hs : ∀ a x, SSet.π₀.mk ((ι a ≫ E.app (op a)).app (op ⦋0⦌) x) ∈ Sx a := fun a x ↦ by
    rw [← (hιE a).π₀_mk_eq x]
    exact π₀_mk_mem_of_componentsSubcomplex (Sx a) x
  have hew : ∀ a, IsWeakEquivalence (componentsLift (Sx a) (ι a ≫ E.app (op a)) (hs a)) :=
    fun a ↦ (IsWeakEquivalence.id _).congr_isHomotopic (isHomotopic_of_comp_ι (by
      rw [Category.id_comp, componentsLift_ι]
      exact hιE a))
  have hmem : ∀ {a b : SimplexCategory} (φ : a ⟶ b), ∀ c ∈ Sx b,
      SSet.mapπ₀ (X.map φ.op) c ∈ Sx a := fun φ c hc ↦ by
    change SSet.mapπ₀ _ _ = _
    rw [← SSet.mapπ₀_comp_apply, E.naturality, SSet.mapπ₀_comp_apply]
    exact congrArg _ hc
  have hvm : ∀ (b : ℕ) (v : Fin (b + 1)) (x),
      SSet.π₀.mk ((ι ⦋b⦌ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ v).op).app (op ⦋0⦌) x) ∈ Sx ⦋0⦌ :=
    fun b v x ↦ by
      have := hmem (SimplexCategory.const ⦋0⦌ ⦋b⦌ v) _
        (π₀_mk_mem_of_componentsSubcomplex (Sx ⦋b⦌) x)
      rwa [SSet.mapπ₀_mk] at this
  let a₀ := componentsLift (Sx ⦋0⦌)
    (ι ⦋m⦌ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op) (hvm m _)
  let b₀ := componentsLift (Sx ⦋0⦌)
    (ι ⦋l⦌ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op) (hvm l _)
  have : Fibration a₀ := fibration_of_comp_mono (i := ι ⦋0⦌) (by
    have := fibration_componentsSubcomplex_ι (X.obj (op ⦋m⦌)) (Sx ⦋m⦌)
    have := hF.fibration_vertex m (Fin.last m)
    rw [componentsLift_ι]
    infer_instance)
  have wa : a₀ ≫ ι ⦋0⦌ ≫ E.app _ = (ι ⦋m⦌ ≫ E.app _) ≫
      X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op := by
    rw [componentsLift_ι_assoc, Category.assoc, Category.assoc, E.naturality]
  have wb : b₀ ≫ ι ⦋0⦌ ≫ E.app _ = (ι ⦋l⦌ ≫ E.app _) ≫
      X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op := by
    rw [componentsLift_ι_assoc, Category.assoc, Category.assoc, E.naturality]
  obtain ⟨w, hw⟩ := hF.exists_isHomotopic_spineMap hK (T := T) wa wb
    (fun c hc ↦ hmem _ c hc) (fun c hc ↦ hmem _ c hc) (hew _) (hew _) (hew _) u hf hb
  have := hF.kanComplex_spine hK m l
  have := hK (op ⦋m + l⦌)
  rw [SSet.mapπ₀_mk]
  refine (IsHomotopic.π₀_mk_eq (v := u ≫ E.app _)
    ((hF.isWeakEquivalence_spineMap hS m l).isHomotopic_of_postcomp ?_) x).symm
  let Ep := pullback.map (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
    (X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op) _ _ _ _ (E.app (op ⦋0⦌))
    (E.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
    (E.naturality (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op)
  have hs₁ : E.app (op ⦋m + l⦌) ≫ spineMap X m l = spineMap X m l ≫ Ep := by
    apply pullback.hom_ext <;>
      simp only [Ep, pairMap, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, E.naturality]
  refine hw.trans (IsHomotopic.trans ?_
    ((hw.postcomp Ep).symm.trans (IsHomotopic.of_eq ?_)))
  · refine IsHomotopic.of_eq ?_
    rw [Category.assoc]
    congr 1
    apply pullback.hom_ext <;>
      simp only [Ep, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, hidem]
  · rw [Category.assoc, Category.assoc, ← hs₁]

/-- In a complete Segal space the collapse of a simplex onto its first vertex is homotopic to
the identity on the components which it fixes. -/
theorem IsCompleteSegalSpace.isHomotopic_map_const_zero (h : X.IsCompleteSegalSpace)
    (a : SimplexCategory) (u : T ⟶ X.obj (op a))
    (hu : ∀ x, SSet.mapπ₀ (X.map (SimplexCategory.const a a 0).op)
      (SSet.π₀.mk (u.app (op ⦋0⦌) x)) = SSet.π₀.mk (u.app _ x)) :
    IsHomotopic u (u ≫ X.map (SimplexCategory.const a a 0).op) := by
  have hdeg : X.map (SimplexCategory.const a a 0).op = X.vertex a 0 ≫ X.degeneracy a := by
    rw [← X.map_comp, ← op_comp, SimplexCategory.const_comp]
    rfl
  induction a using SimplexCategory.rec with | _ m =>
  cases m with
  | zero =>
    refine IsHomotopic.of_eq ?_
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, X.map_id,
      Category.comp_id]
  | succ m =>
    rw [hdeg] at hu ⊢
    refine h.isHomotopic_degenerate m u (fun x ↦ ?_) 0
    rw [← hu x, SSet.mapπ₀_mk]
    exact X.π₀_mk_degeneracy_mem _ _

/-- A complete Segal space has degenerate simplices in a component when both halves have. -/
theorem IsDiscretelyFibrant.mapπ₀_map_const_eq_of_halves (hF : X.IsDiscretelyFibrant)
    (h : X.IsCompleteSegalSpace) {m l : ℕ} (u : T ⟶ X _⦋m + l⦌)
    (hf : ∀ x, SSet.mapπ₀ (X.map (SimplexCategory.const ⦋m⦌ ⦋m⦌ 0).op)
      (SSet.π₀.mk ((u ≫ X.map (frontIncl m l).op).app (op ⦋0⦌) x)) =
        SSet.π₀.mk ((u ≫ X.map (frontIncl m l).op).app _ x))
    (hb : ∀ x, SSet.mapπ₀ (X.map (SimplexCategory.const ⦋l⦌ ⦋l⦌ 0).op)
      (SSet.π₀.mk ((u ≫ X.map (backIncl m l).op).app (op ⦋0⦌) x)) =
        SSet.π₀.mk ((u ≫ X.map (backIncl m l).op).app _ x)) (x : T _⦋0⦌) :
    SSet.mapπ₀ (X.map (SimplexCategory.const ⦋m + l⦌ ⦋m + l⦌ 0).op)
      (SSet.π₀.mk (u.app _ x)) = SSet.π₀.mk (u.app _ x) := by
  have hK := h.isKan
  have hdeg : ∀ a, X.map (SimplexCategory.const a a 0).op = X.vertex a 0 ≫ X.degeneracy a :=
    fun a ↦ by
      rw [← X.map_comp, ← op_comp, SimplexCategory.const_comp]
      rfl
  let Sx : ∀ a : SimplexCategory, Set (SSet.π₀ (X.obj (op a))) := fun a ↦
    {c | SSet.mapπ₀ (X.map (SimplexCategory.const a a 0).op) c = c}
  let ι : ∀ a, (componentsSubcomplex _ (Sx a) : SSet) ⟶ X.obj (op a) := fun a ↦
    (componentsSubcomplex _ (Sx a)).ι
  have : ∀ a, SSet.KanComplex (componentsSubcomplex _ (Sx a) : SSet) := fun a ↦
    have := fibration_componentsSubcomplex_ι (X.obj (op a)) (Sx a)
    isFibrant_of_fibration (ι a)
  have hd : ∀ {a b : SimplexCategory} (φ : a ⟶ b),
      X.degeneracy b ≫ X.map φ.op = X.degeneracy a := fun φ ↦ by
    rw [← X.map_comp, ← op_comp, Subsingleton.elim (φ ≫ _)]
  have hs : ∀ a x, SSet.π₀.mk ((X.degeneracy a).app (op ⦋0⦌) x) ∈ Sx a := fun a x ↦ by
    change SSet.mapπ₀ _ _ = _
    rw [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hd]
  have hew : ∀ a, IsWeakEquivalence (componentsLift (Sx a) (X.degeneracy a) (hs a)) := fun a ↦ by
    refine IsWeakEquivalence.of_isHomotopic (g := ι a ≫ X.vertex a 0) ?_ (isHomotopic_of_comp_ι ?_)
    · refine IsHomotopic.of_eq ?_
      rw [componentsLift_ι_assoc, X.degeneracy_vertex]
    · rw [Category.assoc, componentsLift_ι, Category.id_comp, Category.assoc, ← hdeg]
      exact (h.isHomotopic_map_const_zero a (ι a)
        (π₀_mk_mem_of_componentsSubcomplex (Sx a))).symm
  have hmem : ∀ {a : ℕ} (v : (⦋0⦌ : SimplexCategory) ⟶ ⦋a⦌), ∀ c ∈ Sx ⦋a⦌,
      SSet.mapπ₀ (X.map v.op) c ∈ Sx ⦋0⦌ := fun v c _ ↦ by
    change SSet.mapπ₀ _ _ = _
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, X.map_id,
      SSet.mapπ₀_id_apply]
  obtain ⟨w, hw⟩ := hF.exists_isHomotopic_spineMap hK (T := T) (a := 𝟙 (X _⦋0⦌))
    (b := 𝟙 (X _⦋0⦌)) (sm := X.degeneracy ⦋m⦌) (sl := X.degeneracy ⦋l⦌) (s₀ := X.degeneracy ⦋0⦌)
    ((Category.id_comp _).trans (hd _).symm) ((Category.id_comp _).trans (hd _).symm)
    (fun c hc ↦ hmem _ c hc) (fun c hc ↦ hmem _ c hc) (hew _) (hew _) (hew _) u hf hb
  have := hF.kanComplex_spine hK m l
  have := hK (op ⦋m + l⦌)
  have hu : IsHomotopic u ((w ≫ pullback.fst _ _) ≫ X.degeneracy ⦋m + l⦌) := by
    refine (hF.isWeakEquivalence_spineMap h.toIsSegalSpace m l).isHomotopic_of_postcomp
      (hw.trans (IsHomotopic.of_eq ?_))
    have := pullback.condition (f := 𝟙 (X _⦋0⦌)) (g := 𝟙 (X _⦋0⦌))
    rw [Category.comp_id, Category.comp_id] at this
    apply pullback.hom_ext <;>
      simp only [pairMap, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        hd, this]
  rw [SSet.mapπ₀_mk]
  refine (IsHomotopic.π₀_mk_eq (v := u ≫ X.map (SimplexCategory.const ⦋m + l⦌ ⦋m + l⦌ 0).op)
    ?_ x).symm
  refine hu.trans (IsHomotopic.trans (IsHomotopic.of_eq ?_) (hu.postcomp _).symm)
  simp only [Category.assoc, hdeg, reassoc_of% X.degeneracy_vertex]

end SimplicialSpace

end Canon
