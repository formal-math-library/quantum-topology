import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy

/-!
# Lifts of homotopies from their ends

A map with unique lifts from the first vertex lifts a homotopy from its end as soon as the arrow of
every vertex has a unique lift with the given end.

## Main results

* `SatakeTheory.exists_lift_of_end`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace SatakeTheory

variable {Z X S : SSet.{u}} {p : X ⟶ S}

/-- Edges with the same image and start are equal. -/
private theorem edge_ext (hp : IsDiscreteLeftFibration p) {e e' : X _⦋1⦌}
    (h : p.app _ e = p.app _ e') (h₁ : X.δ 1 e = X.δ 1 e') : e = e' :=
  hp.eq_of_app_eq h ((vertexOf_zero_one e).trans (h₁.trans (vertexOf_zero_one e').symm))

/-- Triangles lift. -/
private theorem exists_triangle (hp : IsDiscreteLeftFibration p) {a b c : S _⦋0⦌} {f : Edge a b}
    {g : Edge b c} {k : Edge a c} (t : Edge.CompStruct f g k) {x : X _⦋0⦌} (hx : p.app _ x = a) :
    ∃ y : X _⦋2⦌, p.app _ (X.δ 2 y) = f.edge ∧ p.app _ (X.δ 0 y) = g.edge ∧
      p.app _ (X.δ 1 y) = k.edge ∧ X.δ 1 (X.δ 2 y) = x ∧ X.δ 1 (X.δ 1 y) = x := by
  have h₀ : vertexOf t.simplex (0 : Fin 3) = a := by
    have h := vertexOf_δ (X := S) (n := 1) 2 t.simplex 0
    rw [t.d₂, vertexOf_zero_one, f.src_eq] at h
    exact h.symm
  obtain ⟨y, ⟨hy, hy₀⟩, -⟩ := hp 2 t.simplex x (hx.trans h₀.symm)
  refine ⟨y, ?_, ?_, ?_, ?_, ?_⟩
  · rw [δ_naturality_apply, hy, t.d₂]
  · rw [δ_naturality_apply, hy, t.d₀]
  · rw [δ_naturality_apply, hy, t.d₁]
  · rw [← vertexOf_zero_one, vertexOf_δ]
    exact hy₀
  · rw [← vertexOf_zero_one, vertexOf_δ]
    exact hy₀

/-- **A homotopy lifts from its end** when the arrow of every vertex does uniquely. -/
theorem exists_lift_of_end (hp : IsDiscreteLeftFibration p) (H : Z ⊗ Δ[1] ⟶ S) (γ : Z ⟶ X)
    (hγ : γ ≫ p = ι₁ ≫ H)
    (h : ∀ z : Z _⦋0⦌, ∃! e : X _⦋1⦌, p.app _ e = (homotopyEdge H z).edge ∧
      X.δ 0 e = γ.app _ z) :
    ∃ l : Z ⊗ Δ[1] ⟶ X, l ≫ p = H ∧ ι₁ ≫ l = γ := by
  choose E hE huniq using h
  let s : Z _⦋0⦌ → X _⦋0⦌ := fun z => X.δ 1 (E z)
  have hs : ∀ z, p.app _ (s z) = (ι₀ ≫ H).app _ z := fun z => by
    rw [δ_naturality_apply, (hE z).1, (homotopyEdge H z).src_eq]
  have hd₂ : ∀ y : X _⦋2⦌, X.δ 0 (X.δ 1 y) = X.δ 0 (X.δ 0 y) := fun y =>
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ_self X (i := (0 : Fin 2))) y |>.symm
  have hd₁ : ∀ y : X _⦋2⦌, X.δ 1 (X.δ 0 y) = X.δ 0 (X.δ 2 y) := fun y =>
    ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ X (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _)) y |>.symm
  have hend : ∀ f : Z _⦋1⦌, vertexOf (hp.liftSimplex (ι₀ ≫ H) s hs f) 1 = s (vertexOf f 1) := by
    intro f
    let e : Edge (Z.δ 1 f) (Z.δ 0 f) := Edge.mk f rfl rfl
    obtain ⟨b, hb₂, hb₀, hb₁, hb, hb'⟩ := exists_triangle hp (homotopyLower H e) (hs (Z.δ 1 f))
    obtain ⟨a, ha₂, ha₀, ha₁, ha, ha'⟩ := exists_triangle hp (homotopyUpper H e) (hs (Z.δ 1 f))
    have hb₂' : X.δ 2 b = E (Z.δ 1 f) := edge_ext hp (hb₂.trans (hE _).1.symm) hb
    have hb₀' : X.δ 0 b = γ.app _ f := by
      refine edge_ext hp (hb₀.trans ?_) ?_
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hγ (op ⦋1⦌)) f).symm
      · rw [hd₁, hb₂', (hE _).2, δ_naturality_apply]
    have hba : X.δ 1 a = X.δ 1 b := edge_ext hp (ha₁.trans hb₁.symm) (ha'.trans hb'.symm)
    have ha₀' : X.δ 0 a = E (Z.δ 0 f) := huniq _ _ ⟨ha₀, by
      rw [← hd₂, hba, hd₂, hb₀', δ_naturality_apply]⟩
    have hf : X.δ 2 a = hp.liftSimplex (ι₀ ≫ H) s hs f := by
      refine edge_ext hp (ha₂.trans (hp.app_liftSimplex _ _ hs f).symm) (ha.trans ?_)
      exact ((vertexOf_zero_one _).symm.trans ((hp.start_liftSimplex _ _ hs f).trans
        (congrArg s (vertexOf_zero_one f)))).symm
    have h₁ : ∀ {Y : SSet.{u}} (y : Y _⦋1⦌), vertexOf y (1 : Fin 2) = Y.δ 0 y :=
      fun y => vertexOf_last_one y
    rw [h₁, h₁, ← hf, ← hd₁, ha₀']
  let σ : Z ⟶ X := hp.liftMap (ι₀ ≫ H) s hs hend
  obtain ⟨l, hl, -, hl₀⟩ := hp.leftFibrations.exists_homotopy_lift (⊥ : Z.Subcomplex).ι H
    (fst _ _ ≫ (⊥ : Z.Subcomplex).ι ≫ σ) σ
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)
    (hp.liftMap_comp (ι₀ ≫ H) s hs hend)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
  refine ⟨l, hl, hp.hom_ext (by rw [Category.assoc, hl, hγ]) fun z => ?_⟩
  have hz : (homotopyEdge l z).edge = E z := by
    refine edge_ext hp (Eq.trans ?_ (hE z).1.symm) ?_
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋1⦌)) _
    · rw [(homotopyEdge l z).src_eq, hl₀]
      exact hp.liftMap_app_vertex (ι₀ ≫ H) s hs hend z
  rw [← (homotopyEdge l z).tgt_eq, hz, (hE z).2]

end SatakeTheory

end
