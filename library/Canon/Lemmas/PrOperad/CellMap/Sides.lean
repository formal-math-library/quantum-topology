/-
Replacements of morphisms on chosen edges, for maps of simplicial sets.
-/
import Canon.Lemmas.PrOperad.CellMap.EdgeGauge

/-!
# Replacing the images of chosen edges

* `CellMap.exists_replaced`: a map is naturally equivalent over pointed finite sets to one that
  has chosen isomorphic morphisms on chosen nondegenerate edges and the old ones on the others,
  the isomorphism of every triangle being conjugated by the isomorphisms on its sides.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

variable (k) in
/-- A morphism of families with an isomorphic one to replace it. -/
structure Side where
  /-- The source. -/
  src : PrOp.Fam.{w} k
  /-- The target. -/
  tgt : PrOp.Fam.{w} k
  /-- The morphism. -/
  old : src ⟶ tgt
  /-- Its replacement. -/
  new : src ⟶ tgt
  /-- The isomorphism. -/
  iso : new ⟶ old

/-- The isomorphism of a triangle with replaced sides. -/
def conjCell {X Y Z : PrOp.Fam.{w} k} {p p' : X ⟶ Y} {q q' : Y ⟶ Z} {h h' : X ⟶ Z} (φ : p' ⟶ p)
    (ψ : q' ⟶ q) (η : h' ⟶ h) (a : h ⟶ p ≫ q) : h' ⟶ p' ≫ q' :=
  η ≫ a ≫ hcomp (Groupoid.inv φ) (Groupoid.inv ψ)

/-- Conjugating back. -/
theorem conjCell_hcomp {X Y Z : PrOp.Fam.{w} k} {p p' : X ⟶ Y} {q q' : Y ⟶ Z} {h h' : X ⟶ Z}
    (φ : p' ⟶ p) (ψ : q' ⟶ q) (η : h' ⟶ h) (a : h ⟶ p ≫ q) :
    conjCell φ ψ η a ≫ hcomp φ ψ = η ≫ a := by
  rw [conjCell, Category.assoc, Category.assoc, ← hcomp_comp, Groupoid.inv_comp,
    Groupoid.inv_comp, hcomp_id, Category.comp_id]

namespace CellMap

variable {K : SSet.{w + 2}}

theorem edge_eq_iff {a b a' b' : K _⦋0⦌} {e : SSet.Edge a b} {e' : SSet.Edge a' b'}
    (h : e.edge = e'.edge) : a = a' ∧ b = b' :=
  ⟨e.src_eq.symm.trans ((congrArg (K.δ 1) h).trans e'.src_eq),
    e.tgt_eq.symm.trans ((congrArg (K.δ 0) h).trans e'.tgt_eq)⟩

/-- A triangle over two edges with given images is a triangle over these morphisms. -/
theorem exists_app_triangle (𝔽 : K ⟶ PrOp.{w} k) {a b c : K _⦋0⦌} {e₁ : SSet.Edge a b}
    {e₂ : SSet.Edge b c} {e : SSet.Edge a c} (t : SSet.Edge.CompStruct e₁ e₂ e)
    {X Y Z : PrOp.Fam.{w} k} {p : X ⟶ Y} {q : Y ⟶ Z} (hp : 𝔽.app _ e₁.edge = PrOp.edge p)
    (hq : 𝔽.app _ e₂.edge = PrOp.edge q) :
    ∃ (h : X ⟶ Z) (α : h ⟶ p ≫ q), 𝔽.app _ t.simplex = PrOp.triangle p q α ∧
      𝔽.app _ e.edge = PrOp.edge h := by
  obtain ⟨D, rfl⟩ : ∃ D : CellMap k K, D.toHom = 𝔽 := ⟨ofHom 𝔽, toHom_ofHom 𝔽⟩
  have h₁ := arr_eq_of_app_edge D.toHom e₁ p hp
  have h₂ := arr_eq_of_app_edge D.toHom e₂ q hq
  rw [ofHom_toHom] at h₁ h₂
  obtain ⟨rfl, rfl, hp'⟩ := Arr.mk.inj h₁
  obtain ⟨-, rfl, hq'⟩ := Arr.mk.inj h₂
  obtain rfl := eq_of_heq hp'
  obtain rfl := eq_of_heq hq'
  exact ⟨D.map e, D.cell t, D.toHom_app_triangle t, D.toHom_app_edge e⟩

/-- The side of a prescription. -/
def side (D : CellMap k K) (p : D.Prescription) : Side.{w} k :=
  ⟨D.obj p.1, D.obj p.2.1, D.map p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩

/-- Chosen edges, each with one replacement of the morphism that is its image, none of them
degenerate. -/
structure IsReplacementSet (𝔽 : K ⟶ PrOp.{w} k) (P : Set (K _⦋1⦌ × Side.{w} k)) : Prop where
  app_eq : ∀ x ∈ P, 𝔽.app _ x.1 = PrOp.edge x.2.old
  eq_of_edge : ∀ x ∈ P, ∀ y ∈ P, x.1 = y.1 → x = y
  ne_degenerate : ∀ x ∈ P, ∀ a : K _⦋0⦌, x.1 ≠ K.σ 0 a

/-- The replacement at chosen edges: each side of a triangle carries either its chosen
replacement or, when it is not chosen, its old morphism. -/
theorem exists_replaced {𝔽 : K ⟶ PrOp.{w} k} {P : Set (K _⦋1⦌ × Side.{w} k)}
    (hP : IsReplacementSet 𝔽 P) :
    ∃ (𝔽' : K ⟶ PrOp.{w} k) (S : ∀ {a b : K _⦋0⦌}, SSet.Edge a b → Side.{w} k),
      AreNaturallyEquivalentOver (PrOp.proj.{w} k) 𝔽 𝔽' ∧
      (∀ {a b : K _⦋0⦌} (e : SSet.Edge a b) (s : Side.{w} k), (e.edge, s) ∈ P → S e = s) ∧
      (∀ {a b : K _⦋0⦌} (e : SSet.Edge a b) {X Y : PrOp.Fam.{w} k} (p : X ⟶ Y),
        𝔽.app _ e.edge = PrOp.edge p → (∀ x ∈ P, x.1 ≠ e.edge) → S e = ⟨X, Y, p, p, 𝟙 p⟩) ∧
      ∀ {a b c : K _⦋0⦌} {e₁ : SSet.Edge a b} {e₂ : SSet.Edge b c} {e : SSet.Edge a c}
        (t : SSet.Edge.CompStruct e₁ e₂ e) {X Y Z : PrOp.Fam.{w} k} {p p' : X ⟶ Y}
        {q q' : Y ⟶ Z} {h h' : X ⟶ Z} (φ : p' ⟶ p) (ψ : q' ⟶ q) (η : h' ⟶ h) (α : h ⟶ p ≫ q),
        𝔽.app _ t.simplex = PrOp.triangle p q α → S e₁ = ⟨X, Y, p, p', φ⟩ →
          S e₂ = ⟨Y, Z, q, q', ψ⟩ → S e = ⟨X, Z, h, h', η⟩ →
          𝔽'.app _ t.simplex = PrOp.triangle p' q' (conjCell φ ψ η α) := by
  obtain ⟨D, rfl⟩ : ∃ D : CellMap k K, D.toHom = 𝔽 := ⟨ofHom 𝔽, toHom_ofHom 𝔽⟩
  let Std : Set D.Prescription := {p | (p.2.2.1.edge, D.side p) ∈ P}
  have hStd : D.IsConsistent Std := by
    refine ⟨?_, fun a r hr => absurd rfl (hP.ne_degenerate _ hr a)⟩
    rintro ⟨a, b, e, r⟩ hp ⟨a', b', e', r'⟩ hq he
    obtain ⟨rfl, rfl⟩ := edge_eq_iff he
    obtain rfl : e = e' := SSet.Edge.ext he
    have h := congrArg Prod.snd (hP.eq_of_edge _ hp _ hq he)
    simp only [side, Side.mk.injEq, heq_eq_eq, true_and] at h
    obtain ⟨g, θ⟩ := r
    obtain ⟨g', θ'⟩ := r'
    obtain ⟨rfl, hθ⟩ := h
    obtain rfl := eq_of_heq hθ
    rfl
  let S : ∀ {a b : K _⦋0⦌}, SSet.Edge a b → Side.{w} k := fun {a b} e =>
    D.side ⟨a, b, e, D.prescribed Std e⟩
  refine ⟨(D.gauged hStd).toHom, S, D.areNaturallyEquivalentOver_gauged hStd, ?_, ?_, ?_⟩
  · rintro a b e ⟨X, Y, old, new, iso⟩ hs
    have h := arr_eq_of_app_edge D.toHom e old (hP.app_eq _ hs)
    rw [ofHom_toHom] at h
    obtain ⟨rfl, rfl, ho⟩ := Arr.mk.inj h
    obtain rfl := eq_of_heq ho
    exact congrArg (fun r => D.side ⟨a, b, e, r⟩)
      (prescribed_eq hStd (r := ⟨new, iso⟩) hs)
  · intro a b e X Y p hp hne
    have h := arr_eq_of_app_edge D.toHom e p hp
    rw [ofHom_toHom] at h
    obtain ⟨rfl, rfl, ho⟩ := Arr.mk.inj h
    obtain rfl := eq_of_heq ho
    refine congrArg (fun r : D.Replacement e => D.side ⟨a, b, e, r⟩)
      (?_ : D.prescribed Std e = ⟨D.map e, 𝟙 _⟩)
    unfold prescribed
    rw [dif_neg fun ⟨r, hr⟩ => hne _ hr rfl]
    rfl
  · intro a b c e₁ e₂ e t X Y Z p p' q q' h h' φ ψ η α ht h₁ h₂ h₀
    have hT := tri_eq_of_app_triangle D.toHom t p q α ht
    rw [ofHom_toHom] at hT
    obtain ⟨rfl, rfl, rfl, hp, hq, hh, hα⟩ := Tri.mk.inj hT
    obtain rfl := eq_of_heq hp
    obtain rfl := eq_of_heq hq
    obtain rfl := eq_of_heq hh
    obtain rfl := eq_of_heq hα
    have read : ∀ {u v : K _⦋0⦌} {f : SSet.Edge u v} {g : D.obj u ⟶ D.obj v} {θ : g ⟶ D.map f},
        S f = ⟨_, _, D.map f, g, θ⟩ → D.prescribed Std f = ⟨g, θ⟩ := by
      intro u v f g θ hS
      change D.side ⟨u, v, f, D.prescribed Std f⟩ = _ at hS
      generalize D.prescribed Std f = r at hS ⊢
      obtain ⟨g', θ'⟩ := r
      simp only [side, Side.mk.injEq, heq_eq_eq, true_and] at hS
      obtain ⟨rfl, hθ⟩ := hS
      obtain rfl := eq_of_heq hθ
      rfl
    rw [toHom_app_triangle]
    exact congrArg (fun T : Tri k => PrOp.triangle T.hom₀₁ T.hom₁₂ T.cell)
      (congr (congr (congrArg (fun (r₁ : D.Replacement e₁) (r₂ : D.Replacement e₂)
          (r : D.Replacement e) =>
          (⟨_, _, _, r₁.1, r₂.1, r.1, r.2 ≫ D.cell t ≫
            hcomp (Groupoid.inv r₁.2) (Groupoid.inv r₂.2)⟩ : Tri k))
        (read h₁)) (read h₂)) (read h₀))

end CellMap

end FactorizationHomology.Bridge

end
