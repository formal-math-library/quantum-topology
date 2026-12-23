import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianInitialExtension
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.SpanDiagram.LevelPoints
import Canon.Lemmas.MainEquivalence.TensorLinear.MarkedSides

/-!
# Objects at a marked position, with units at the other positions

Let a category have two sides, and let its objects carry tuples of positions, with a marked position
for the objects on the first side.  In a family of symmetric monoidal infinity-categories, objects
at the marked position extend to a section with the units at the other positions and on the second
side: the objects over the empty tuple are final over the base, so the given ones extend by them,
and coCartesian transport adds the other positions.

## Main results

* `SatakeTheory.MainEquivalence.exists_markedSection`: the section.
-/

universe w

open CategoryTheory SSet Simplicial CartesianMonoidalCategory MonoidalCategory InfinityCat Opposite

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {E B Z : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} (hp : IsCoCartesianFamily p)
  {U : B ⊗ NFin.{w} ⟶ E} (hU : U ≫ p = 𝟙 _) (hUc : ∀ e, IsCoCartesianEdge p (U.app (op ⦋1⦌) e))
  {D : Type w} [Category.{0} D] (χ : D ⥤ Fin 2) {G : D ⥤ FinPtd.{w}} (γ : χ ⋙ markChain ⟶ G)
  (t : Z ⟶ nerve D) (b : Z ⟶ B)

/-- A simplex that ends on the first side lies on it. -/
theorem mem_sidePart_zero {n : ℕ} {x : Z _⦋n⦌} (h : χ.obj (nerveEquiv (t.app (op ⦋0⦌)
    (Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x))) = 0) :
    x ∈ (sidePart χ t 0).obj (op ⦋n⦌) := by
  have key : ∀ v : ⦋0⦌ ⟶ ⦋n⦌, nerveEquiv (t.app (op ⦋0⦌) (Z.map v.op x)) =
      (t.app (op ⦋n⦌) x).obj (v.toOrderHom 0) := fun v => by
    rw [NatTrans.naturality_apply]
    rfl
  intro v
  refine le_antisymm ?_ (Fin.zero_le _)
  change χ.obj (nerveEquiv (t.app (op ⦋0⦌) (Z.map v.op x))) ≤ 0
  rw [← h, key, key]
  exact leOfHom (χ.map ((t.app (op ⦋n⦌) x).map (homOfLE (Fin.le_last _))))

/-- The start of the transport to the tuples. -/
abbrev markedBase : Z ⟶ B ⊗ NFin.{w} :=
  lift b (t ≫ nerveMap (χ ⋙ markChain))

/-- On a side the base has a constant tuple. -/
theorem sidePart_ι_markedBase (i : Fin 2) :
    (sidePart χ t i).ι ≫ markedBase χ t b =
      (sidePart χ t i).ι ≫ lift b (SSet.const (nerveEquiv.symm (markChain.{w}.obj i))) := by
  rw [comp_lift, comp_lift]
  refine congrArg (lift _) (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h : ∀ j, ((t.app d x.1) ⋙ χ).obj j = i := fun j => by
    have := x.2 (SimplexCategory.const ⦋0⦌ d.unop j)
    change χ.obj (nerveEquiv (t.app (op ⦋0⦌) (Z.map _ x.1))) = i at this
    rwa [NatTrans.naturality_apply] at this
  have hc : (t.app d x.1) ⋙ χ = (Functor.const _).obj i :=
    CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _
  refine (congrArg (· ⋙ markChain.{w}) hc).trans ?_
  exact Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (markChain.map_id i)

variable [Quasicategory B]

include hp hU in
/-- **Objects over the marked position extend by the values over the empty tuple.** -/
theorem exists_extension_markedBase {a : (sidePart χ t 0 : SSet.{w}) ⟶ E}
    (ha : a ≫ p = (sidePart χ t 0).ι ≫ lift b (SSet.const (NFin.pt.{w} 1)))
    (hac : ∀ e, IsCoCartesianEdge p (a.app (op ⦋1⦌) e)) :
    ∃ s : Z ⟶ E, s ≫ p = markedBase χ t b ∧ (∀ e, IsCoCartesianEdge p (s.app (op ⦋1⦌) e)) ∧
      (sidePart χ t 0).ι ≫ s = a ∧
      (sidePart χ t 1).ι ≫ s = (sidePart χ t 1).ι ≫ markedBase χ t b ≫ U := by
  have := quasicategory_tensor_NFin B
  have hfin : ∀ x : E _⦋0⦌, (p.app _ x).2 = NFin.pt 0 → IsFinalOver p x := fun x hx =>
    hp.isFinalOver_zero _ x (Prod.ext rfl hx)
  obtain ⟨f, hf₀, hf₁⟩ := exists_map_on_union (sidePart χ t 0).ι (sidePart χ t 1).ι a
    ((sidePart χ t 1).ι ≫ markedBase χ t b ≫ U) fun d x y h => by
      have h₀ := x.2 (SimplexCategory.const ⦋0⦌ d.unop 0)
      have h₁ := y.2 (SimplexCategory.const ⦋0⦌ d.unop 0)
      rw [← (show x.1 = y.1 from h)] at h₁
      exact absurd ((show _ = (0 : Fin 2) from h₀).symm.trans h₁) (by decide)
  let A : Z.Subcomplex := Subcomplex.range (sidePart χ t 0).ι ⊔ Subcomplex.range (sidePart χ t 1).ι
  have hside : ∀ v : Z _⦋0⦌, χ.obj (nerveEquiv (t.app _ v)) ≠ 0 →
      v ∈ (sidePart χ t 1).obj (op ⦋0⦌) := fun v hv =>
    (vertex_mem_fullSubcomplex_iff v).2 (Fin.eq_one_of_ne_zero _ hv)
  have hA : ∀ v : Z _⦋0⦌, v ∈ A.obj (op ⦋0⦌) := fun v => by
    by_cases h : χ.obj (nerveEquiv (t.app _ v)) = 0
    · exact Or.inl ⟨⟨v, (vertex_mem_fullSubcomplex_iff v).2 h⟩, rfl⟩
    · exact Or.inr ⟨⟨v, hside v h⟩, rfl⟩
  have hUp : ((sidePart χ t 1).ι ≫ markedBase χ t b ≫ U) ≫ p =
      (sidePart χ t 1).ι ≫ markedBase χ t b := by
    rw [Category.assoc, Category.assoc, hU, Category.comp_id]
  have htgt {v : Z _⦋0⦌} (hv : v ∈ (sidePart χ t 1).obj (op ⦋0⦌)) :
      ((markedBase χ t b).app _ v).2 = NFin.pt 0 := (congrArg Prod.snd
        (ConcreteCategory.congr_hom (NatTrans.congr_app (sidePart_ι_markedBase χ t b 1)
          (op ⦋0⦌)) ⟨v, hv⟩)).trans (SSet.const_app_vertex (NFin.pt.{w} 0) v)
  obtain ⟨s, hsf, hsp⟩ := IsFinalOver.exists_extension (π := p) A hA f (markedBase χ t b) (by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨y, hy⟩ => ?_
    rcases hy with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact (congrArg (p.app d) (hf₀ d c _)).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ha.trans (sidePart_ι_markedBase χ t b 0).symm) d) c)
    · exact (congrArg (p.app d) (hf₁ d c _)).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app hUp d) c)) fun n x _ hx => by
    let v := Z.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op x
    have hv : v ∈ (sidePart χ t 1).obj (op ⦋0⦌) :=
      hside v fun h => hx (Or.inl ⟨⟨x, mem_sidePart_zero χ t h⟩, rfl⟩)
    exact hfin _ ((congrArg (fun y => (p.app _ y).2) (hf₁ _ ⟨v, hv⟩ _)).trans ((congrArg Prod.snd
      (ConcreteCategory.congr_hom (NatTrans.congr_app hUp _) ⟨v, hv⟩)).trans (htgt hv)))
  have h₀ : (sidePart χ t 0).ι ≫ s = a :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun c => (ConcreteCategory.congr_hom
      (NatTrans.congr_app hsf d) ⟨c.1, Or.inl ⟨c, rfl⟩⟩).trans (hf₀ d c _)
  refine ⟨s, hsp, fun e => ?_, h₀, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun c =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hsf d) ⟨c.1, Or.inr ⟨c, rfl⟩⟩).trans
      (hf₁ d c _)⟩
  have hδ : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) := by
    ext i; fin_cases i; rfl
  by_cases h : χ.obj (nerveEquiv (t.app _ (Z.δ 0 e))) = 0
  · have he := mem_sidePart_zero χ t (n := 1) (x := e) (hδ ▸ h)
    have := hac ⟨e, he⟩
    rwa [← h₀] at this
  · refine hp.1.isCoCartesianEdge_of_final_target _ fun x hx => hfin x ((congrArg Prod.snd
      (hx.trans ((congrArg (p.app _) (δ_naturality_apply s 0 e).symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hsp _) (Z.δ 0 e))))).trans
          (htgt (hside _ h)))

include hp hU hUc in
/-- **A family of objects on one side, with units at the other positions and on the other side.** -/
theorem exists_markedSection {a : (sidePart χ t 0 : SSet.{w}) ⟶ E}
    (ha : a ≫ p = (sidePart χ t 0).ι ≫ lift b (SSet.const (NFin.pt.{w} 1)))
    (hac : ∀ e, IsCoCartesianEdge p (a.app (op ⦋1⦌) e)) :
    ∃ s : Z ⟶ E, s ≫ p = lift b (t ≫ nerveMap G) ∧
      (∀ e, IsCoCartesianEdge p (s.app (op ⦋1⦌) e)) ∧
      (sidePart χ t 1).ι ≫ s = (sidePart χ t 1).ι ≫ lift b (t ≫ nerveMap G) ≫ U ∧
      ∃ H : (sidePart χ t 0 : SSet.{w}) ⊗ Δ[1] ⟶ E, ι₀ ≫ H = a ∧
        ι₁ ≫ H = (sidePart χ t 0).ι ≫ s ∧
        H ≫ p = lift (fst _ _ ≫ (sidePart χ t 0).ι ≫ b)
          (((sidePart χ t 0).ι ≫ t) ▷ Δ[1] ≫ nerveHomotopy γ) ∧
        ∀ z, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ H)) := by
  have := quasicategory_tensor_NFin B
  obtain ⟨s, hs, hsc, hs₀, hs₁⟩ := exists_extension_markedBase hp hU χ t b ha hac
  let h : Z ⊗ Δ[1] ⟶ B ⊗ NFin.{w} := lift (fst _ _ ≫ b) (t ▷ Δ[1] ≫ nerveHomotopy γ)
  have h₀ : ι₀ ≫ h = markedBase χ t b := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ι₀_fst_assoc, lift_fst]
    · rw [Category.assoc, lift_snd, lift_snd]
      exact (ι₀_comp_assoc _ _).trans (congrArg (t ≫ ·) (ι₀_nerveHomotopy γ))
  have h₁ : ι₁ ≫ h = lift b (t ≫ nerveMap G) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ι₁_fst_assoc]
      exact (lift_fst b (t ≫ nerveMap G)).symm
    · rw [Category.assoc, lift_snd]
      exact ((ι₁_comp_assoc _ _).trans (congrArg (t ≫ ·) (ι₁_nerveHomotopy γ))).trans
        (lift_snd b (t ≫ nerveMap G)).symm
  obtain ⟨F, hF, hFU, hF₀, hFc⟩ := hp.1.exists_coCartesian_homotopy_of_mono (sidePart χ t 1).ι s h
    ((sidePart χ t 1).ι ▷ Δ[1] ≫ h ≫ U) (h₀.trans hs.symm)
    (by rw [Category.assoc, Category.assoc, hU, Category.comp_id])
    (by rw [hs₁, ← h₀, ι₀_comp_assoc, Category.assoc]) fun z => by
      rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact hUc _
  refine ⟨ι₁ ≫ F, by rw [Category.assoc, hF, h₁], fun e => ?_, ?_, (sidePart χ t 0).ι ▷ Δ[1] ≫ F,
    ?_, ?_, ?_, fun z => ?_⟩
  · exact isCoCartesianEdge_app_end hp.1.1 F e (by rw [hF₀]; exact hsc e) hFc
  · rw [← h₁, ← ι₁_comp_assoc, hFU, ι₁_comp_assoc]
    exact congrArg ((sidePart χ t 1).ι ≫ ·) (Category.assoc _ _ _).symm
  · rw [ι₀_comp_assoc, hF₀, hs₀]
  · rw [ι₁_comp_assoc]
  · rw [Category.assoc, hF, comp_lift, whiskerRight_fst_assoc, comp_whiskerRight_assoc]
    rfl
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hFc _

end SatakeTheory.MainEquivalence
