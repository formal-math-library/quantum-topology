import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FreeLinear.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SegalFamily

/-!
# Simplices with given faces

In a simplicial infinity-category with the Segal condition we consider the simplices whose first and
last faces are given, and whose edge between the two is free.  This edge determines them.

## Main definitions and results

* `Supplements.givenFaces Φ p q x y`: the simplices with face `x` along `p` and `y` along `q`.
* `Supplements.restrictTo`: restriction along an operator.
* `Supplements.IsSegalFamily.isEquivalence_restrictTo`: restrictions that keep the free edge are
  equivalences.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat SimplexCategory

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}} {i j i' j' k l m n : ℕ}

/-! ### Restriction -/

/-- Restriction of simplices along an operator. -/
def restrictTo (ψ : ⦋m⦌ ⟶ ⦋n⦌) {S : (Φ _⦋n⦌).Subcomplex} {T : (Φ _⦋m⦌).Subcomplex}
    (h : S ≤ T.preimage (Φ.map ψ.op)) : (S : SSet.{u}) ⟶ T :=
  SSet.Subcomplex.lift (S.ι ≫ Φ.map ψ.op) (by
    rintro d _ ⟨z, rfl⟩
    exact h d z.2)

@[reassoc (attr := simp)]
theorem restrictTo_ι (ψ : ⦋m⦌ ⟶ ⦋n⦌) {S : (Φ _⦋n⦌).Subcomplex} {T : (Φ _⦋m⦌).Subcomplex}
    (h : S ≤ T.preimage (Φ.map ψ.op)) : restrictTo ψ h ≫ T.ι = S.ι ≫ Φ.map ψ.op :=
  rfl

/-- Restrictions of restrictions depend only on the composite operator. -/
theorem restrictTo_comp_comm {ψ : ⦋m⦌ ⟶ ⦋n⦌} {ψ' : ⦋k⦌ ⟶ ⦋m⦌} {φ : ⦋l⦌ ⟶ ⦋n⦌} {φ' : ⦋k⦌ ⟶ ⦋l⦌}
    (e : ψ' ≫ ψ = φ' ≫ φ) {S : (Φ _⦋n⦌).Subcomplex} {T : (Φ _⦋m⦌).Subcomplex}
    {U : (Φ _⦋k⦌).Subcomplex} {T' : (Φ _⦋l⦌).Subcomplex} (h : S ≤ T.preimage (Φ.map ψ.op))
    (h' : T ≤ U.preimage (Φ.map ψ'.op)) (k : S ≤ T'.preimage (Φ.map φ.op))
    (k' : T' ≤ U.preimage (Φ.map φ'.op)) :
    restrictTo ψ h ≫ restrictTo ψ' h' = restrictTo φ k ≫ restrictTo φ' k' := by
  rw [← cancel_mono U.ι]
  simp only [Category.assoc, restrictTo_ι, restrictTo_ι_assoc, ← Φ.map_comp, ← op_comp, e]

/-! ### Given faces -/

variable (Φ) in
/-- The simplices with face `x` along `p` and face `y` along `q`. -/
abbrev givenFaces (p : ⦋i⦌ ⟶ ⦋n⦌) (q : ⦋j⦌ ⟶ ⦋n⦌) (x : Φ _⦋i⦌ _⦋0⦌) (y : Φ _⦋j⦌ _⦋0⦌) :
    (Φ _⦋n⦌).Subcomplex :=
  fibre (lift (Φ.map p.op) (Φ.map q.op)) ((x, y) : (Φ _⦋i⦌ ⊗ Φ _⦋j⦌ : SSet.{u}) _⦋0⦌)

variable {p : ⦋i⦌ ⟶ ⦋n⦌} {q : ⦋j⦌ ⟶ ⦋n⦌} {x : Φ _⦋i⦌ _⦋0⦌} {y : Φ _⦋j⦌ _⦋0⦌}

theorem range_le_givenFaces_iff {K : SSet.{u}} {f : K ⟶ Φ _⦋n⦌} :
    SSet.Subcomplex.range f ≤ givenFaces Φ p q x y ↔
      f ≫ Φ.map p.op = SSet.const x ∧ f ≫ Φ.map q.op = SSet.const y := by
  refine ⟨fun h => ?_, fun h => range_le_fibre _ _ f ((comp_lift _ _ _).trans
    (congrArg₂ lift h.1 h.2))⟩
  have := congrArg (SSet.Subcomplex.lift f h ≫ ·) (fibre_ι_comp (lift (Φ.map p.op) (Φ.map q.op))
    ((x, y) : (Φ _⦋i⦌ ⊗ Φ _⦋j⦌ : SSet.{u}) _⦋0⦌))
  exact ⟨congrArg (· ≫ fst _ _) this, congrArg (· ≫ snd _ _) this⟩

theorem givenFaces_ι_fst : (givenFaces Φ p q x y).ι ≫ Φ.map p.op = SSet.const x :=
  (range_le_givenFaces_iff.1 (Subfunctor.range_ι (givenFaces Φ p q x y)).le).1

theorem givenFaces_ι_snd : (givenFaces Φ p q x y).ι ≫ Φ.map q.op = SSet.const y :=
  (range_le_givenFaces_iff.1 (Subfunctor.range_ι (givenFaces Φ p q x y)).le).2

/-- Restriction of simplices with given faces restricts the faces. -/
theorem givenFaces_le {ψ : ⦋m⦌ ⟶ ⦋n⦌} {p' : ⦋i'⦌ ⟶ ⦋m⦌} {q' : ⦋j'⦌ ⟶ ⦋m⦌} {x' : Φ _⦋i'⦌ _⦋0⦌}
    {y' : Φ _⦋j'⦌ _⦋0⦌} (α : ⦋i'⦌ ⟶ ⦋i⦌) (β : ⦋j'⦌ ⟶ ⦋j⦌) (hp : p' ≫ ψ = α ≫ p)
    (hq : q' ≫ ψ = β ≫ q) (hx : (Φ.map α.op).app _ x = x') (hy : (Φ.map β.op).app _ y = y') :
    givenFaces Φ p q x y ≤ (givenFaces Φ p' q' x' y').preimage (Φ.map ψ.op) := by
  subst hx hy
  intro d z hz
  refine (range_le_givenFaces_iff (f := (givenFaces Φ p q x y).ι ≫ Φ.map ψ.op)).2 ⟨?_, ?_⟩ d
    ⟨⟨z, hz⟩, rfl⟩
  · rw [Category.assoc, ← Φ.map_comp, ← op_comp, hp, op_comp, Φ.map_comp, ← Category.assoc,
      givenFaces_ι_fst, SSet.const_comp]
  · rw [Category.assoc, ← Φ.map_comp, ← op_comp, hq, op_comp, Φ.map_comp, ← Category.assoc,
      givenFaces_ι_snd, SSet.const_comp]

/-- Simplices extend along a first and a last face that meet in a vertex. -/
theorem IsSegalFamily.exists_lift_faces (hΦ : IsSegalFamily Φ) (hn : n = i + j)
    (hp : ∀ a, (p a : ℕ) = a) (hq : ∀ b, (q b : ℕ) = b + i) {K L : SSet.{u}} (e : K ⟶ L) [Mono e]
    (u : K ⟶ Φ _⦋n⦌) (f : L ⟶ Φ _⦋i⦌) (g : L ⟶ Φ _⦋j⦌)
    (hfg : f ≫ Φ.map (const ⦋0⦌ ⦋i⦌ (Fin.last i)).op = g ≫ Φ.map (const ⦋0⦌ ⦋j⦌ 0).op)
    (hf : e ≫ f = u ≫ Φ.map p.op) (hg : e ≫ g = u ≫ Φ.map q.op) :
    ∃ w, e ≫ w = u ∧ w ≫ Φ.map p.op = f ∧ w ≫ Φ.map q.op = g := by
  have h : Φ.map p.op ≫ Φ.map (const ⦋0⦌ ⦋i⦌ (Fin.last i)).op =
      Φ.map q.op ≫ Φ.map (const ⦋0⦌ ⦋j⦌ 0).op := by
    rw [← Φ.map_comp, ← Φ.map_comp, ← op_comp, ← op_comp]
    refine congrArg (fun θ => Φ.map (Quiver.Hom.op θ)) ?_
    ext c : 4
    exact (hp _).trans ((zero_add i).symm.trans (hq 0).symm)
  have := hΦ.rlp_lift_of_eq hn hp hq rfl rfl h e inferInstance
  have sq : CommSq u e (pullback.lift _ _ h) (pullback.lift f g hfg) := ⟨by
    refine pullback.hom_ext ?_ ?_ <;> rw [Category.assoc, Category.assoc]
    · exact (congrArg (u ≫ ·) (pullback.lift_fst _ _ h)).trans
        (hf.symm.trans (congrArg (e ≫ ·) (pullback.lift_fst _ _ hfg).symm))
    · exact (congrArg (u ≫ ·) (pullback.lift_snd _ _ h)).trans
        (hg.symm.trans (congrArg (e ≫ ·) (pullback.lift_snd _ _ hfg).symm))⟩
  obtain ⟨w, hw, hw'⟩ : ∃ w, e ≫ w = u ∧ w ≫ pullback.lift _ _ h = pullback.lift f g hfg :=
    ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  refine ⟨w, hw, ?_, ?_⟩
  · rw [← pullback.lift_fst _ _ h, ← Category.assoc, hw', pullback.lift_fst]
  · rw [← pullback.lift_snd _ _ h, ← Category.assoc, hw', pullback.lift_snd]

/-! ### The free edge -/

/-- The faces `p` and `q` of a simplex are its parts before and after the edge `e`. -/
structure IsAround (p : ⦋i⦌ ⟶ ⦋n⦌) (e : ⦋1⦌ ⟶ ⦋n⦌) (q : ⦋j⦌ ⟶ ⦋n⦌) : Prop where
  length_eq : n = i + (1 + j)
  before a : (p a : ℕ) = a
  edge c : (e c : ℕ) = c + i
  after b : (q b : ℕ) = b + 1 + i

variable {e : ⦋1⦌ ⟶ ⦋n⦌}

/-- The ends of the free edge belong to the given faces. -/
theorem IsAround.ends_comp_eq (h : IsAround p e q) :
    SimplexCategory.δ (n := 0) 1 ≫ e = const ⦋0⦌ ⦋i⦌ (Fin.last i) ≫ p ∧
      SimplexCategory.δ (n := 0) 0 ≫ e = const ⦋0⦌ ⦋j⦌ 0 ≫ q := by
  constructor <;> ext c : 4 <;> obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) _ _
  exacts [((h.edge 0).trans (zero_add i)).trans (h.before (Fin.last i)).symm,
    (h.edge 1).trans (h.after 0).symm]

variable {a b : Φ _⦋0⦌ _⦋0⦌}

/-- The free edge joins the given faces. -/
theorem IsAround.givenFaces_le (h : IsAround p e q)
    (hx : (Φ.map (const ⦋0⦌ ⦋i⦌ (Fin.last i)).op).app _ x = a)
    (hy : (Φ.map (const ⦋0⦌ ⦋j⦌ 0).op).app _ y = b) :
    givenFaces Φ p q x y ≤ (arrowsBetween Φ a b).preimage (Φ.map e.op) :=
  Supplements.givenFaces_le _ _ h.ends_comp_eq.1 h.ends_comp_eq.2 hx hy

/-- **The free edge determines a simplex with given faces.** -/
theorem IsSegalFamily.rlp_restrictTo (hΦ : IsSegalFamily Φ) (h : IsAround p e q)
    (hx : (Φ.map (const ⦋0⦌ ⦋i⦌ (Fin.last i)).op).app _ x = a)
    (hy : (Φ.map (const ⦋0⦌ ⦋j⦌ 0).op).app _ y = b) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictTo e (h.givenFaces_le hx hy)) := by
  obtain ⟨hα, hβ⟩ := h.ends_comp_eq
  intro K L d hd
  have : Mono d := hd
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨rfl, hp, he, hq⟩ := id h
  subst hx hy
  let q₁ : ⦋1 + j⦌ ⟶ ⦋i + (1 + j)⦌ := subinterval i (1 + j) le_rfl
  let e₁ : ⦋1⦌ ⟶ ⦋1 + j⦌ := subinterval 0 1 (by lia)
  let q₀ : ⦋j⦌ ⟶ ⦋1 + j⦌ := subinterval 1 j le_rfl
  have he₁ : e₁ ≫ q₁ = e := by
    ext c : 4
    exact (he c).symm
  have hq₀ : q₀ ≫ q₁ = q := by
    ext c : 4
    exact (hq c).symm
  obtain ⟨w₁, hw₁, hwe, hwq⟩ := hΦ.exists_lift_faces (p := e₁) (q := q₀) rfl (fun _ => rfl)
    (fun _ => rfl) d (u ≫ (givenFaces Φ p q x y).ι ≫ Φ.map q₁.op)
    (v ≫ (arrowsBetween Φ _ _).ι) (SSet.const y) (by
      rw [SSet.const_comp, Category.assoc,
        (by decide : const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ 0)]
      exact congrArg (v ≫ ·) (givenFaces_ι_snd (p := SimplexCategory.δ 1))) (by
      rw [← Category.assoc, ← sq.w, Category.assoc, restrictTo_ι, Category.assoc, Category.assoc,
        ← Φ.map_comp, ← op_comp, he₁]) (by
      rw [Category.assoc, Category.assoc, ← Φ.map_comp, ← op_comp, hq₀, givenFaces_ι_snd]
      rfl)
  obtain ⟨w, hw, hwp, hwq₁⟩ := hΦ.exists_lift_faces (p := p) (q := q₁) rfl hp
    (fun _ => rfl) d (u ≫ (givenFaces Φ p q x y).ι) (SSet.const x) w₁ (by
      have h₀ : const ⦋0⦌ ⦋1 + j⦌ 0 = SimplexCategory.δ 1 ≫ e₁ := by
        ext c : 4
        obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
      rw [SSet.const_comp, h₀, op_comp, Φ.map_comp, ← Category.assoc, hwe, Category.assoc]
      exact (congrArg (v ≫ ·) (givenFaces_ι_fst (q := SimplexCategory.δ 0))).symm) (by
      rw [Category.assoc, givenFaces_ι_fst]
      rfl) (by
      rw [hw₁, Category.assoc])
  have h₁ : w ≫ Φ.map q.op = SSet.const y := by
    rw [← hq₀, op_comp, Φ.map_comp, ← Category.assoc, hwq₁, hwq]
  have h₂ : w ≫ Φ.map e.op = v ≫ (arrowsBetween Φ _ _).ι := by
    rw [← he₁, op_comp, Φ.map_comp, ← Category.assoc, hwq₁, hwe]
  exact ⟨⟨SSet.Subcomplex.lift w (range_le_givenFaces_iff.2 ⟨hwp, h₁⟩),
    (cancel_mono (givenFaces Φ p q x y).ι).1 hw, (cancel_mono (arrowsBetween Φ _ _).ι).1 h₂⟩⟩

/-- The arrows between two objects form an infinity-category. -/
theorem IsSegalFamily.quasicategory_arrowsBetween (hΦ : IsSegalFamily Φ) (a b : Φ _⦋0⦌ _⦋0⦌) :
    SSet.Quasicategory (arrowsBetween Φ a b : SSet.{u}) :=
  have := hΦ.isIsofibration_ends.2.2.1
  quasicategory_fibre (segalFamilyEnds Φ) _

/-- The simplices with given faces around an edge form an infinity-category. -/
theorem IsSegalFamily.quasicategory_givenFaces (hΦ : IsSegalFamily Φ) (h : IsAround p e q) :
    SSet.Quasicategory (givenFaces Φ p q x y : SSet.{u}) :=
  have := hΦ.quasicategory_arrowsBetween
  quasicategory_of_rlp (hΦ.rlp_restrictTo h rfl rfl)

/-- The free edge is an equivalence. -/
theorem IsSegalFamily.isEquivalence_edge (hΦ : IsSegalFamily Φ) (h : IsAround p e q)
    (hx : (Φ.map (const ⦋0⦌ ⦋i⦌ (Fin.last i)).op).app _ x = a)
    (hy : (Φ.map (const ⦋0⦌ ⦋j⦌ 0).op).app _ y = b) :
    IsEquivalence (restrictTo e (h.givenFaces_le hx hy)) :=
  have := hΦ.quasicategory_arrowsBetween a b
  have := hΦ.quasicategory_givenFaces (x := x) (y := y) h
  isEquivalence_of_trivialFibration _ fun _ =>
    hΦ.rlp_restrictTo h hx hy _ (MorphismProperty.monomorphisms.infer_property _)

/-- **Restrictions that keep the free edge are equivalences.** -/
theorem IsSegalFamily.isEquivalence_restrictTo (hΦ : IsSegalFamily Φ) (h : IsAround p e q)
    {ψ : ⦋m⦌ ⟶ ⦋n⦌} {p' : ⦋i'⦌ ⟶ ⦋m⦌} {q' : ⦋j'⦌ ⟶ ⦋m⦌} {e' : ⦋1⦌ ⟶ ⦋m⦌} (h' : IsAround p' e' q')
    (he : e' ≫ ψ = e) {x' : Φ _⦋i'⦌ _⦋0⦌} {y' : Φ _⦋j'⦌ _⦋0⦌} (α : ⦋i'⦌ ⟶ ⦋i⦌) (β : ⦋j'⦌ ⟶ ⦋j⦌)
    (hp : p' ≫ ψ = α ≫ p) (hq : q' ≫ ψ = β ≫ q) (hx : (Φ.map α.op).app _ x = x')
    (hy : (Φ.map β.op).app _ y = y') :
    IsEquivalence (restrictTo ψ (givenFaces_le (x := x) (y := y) α β hp hq hx hy)) := by
  subst hx hy he
  have hα : const ⦋0⦌ ⦋i'⦌ (Fin.last i') ≫ α = const ⦋0⦌ ⦋i⦌ (Fin.last i) := by
    have := h.ends_comp_eq.1
    rw [← Category.assoc, h'.ends_comp_eq.1, Category.assoc, hp, ← Category.assoc] at this
    ext c : 4
    exact (h.before _).symm.trans ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋n⦌ => (θ c : ℕ)) this).trans
      (h.before _))
  have hβ : const ⦋0⦌ ⦋j'⦌ 0 ≫ β = const ⦋0⦌ ⦋j⦌ 0 := by
    have := h.ends_comp_eq.2
    rw [← Category.assoc, h'.ends_comp_eq.2, Category.assoc, hq, ← Category.assoc] at this
    ext c : 4
    exact Nat.add_right_cancel (Nat.add_right_cancel ((h.after _).symm.trans
      ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋n⦌ => (θ c : ℕ)) this).trans (h.after _))))
  refine (hΦ.isEquivalence_edge h' rfl rfl).of_comp_right ?_
  have hx : (Φ.map (const ⦋0⦌ ⦋i⦌ (Fin.last i)).op).app _ x =
      (Φ.map (const ⦋0⦌ ⦋i'⦌ (Fin.last i')).op).app _ ((Φ.map α.op).app _ x) := by
    rw [← hα, op_comp, Φ.map_comp]
    rfl
  have hy : (Φ.map (const ⦋0⦌ ⦋j⦌ 0).op).app _ y =
      (Φ.map (const ⦋0⦌ ⦋j'⦌ 0).op).app _ ((Φ.map β.op).app _ y) := by
    rw [← hβ, op_comp, Φ.map_comp]
    rfl
  refine Eq.mpr (congrArg IsEquivalence ((cancel_mono (arrowsBetween Φ _ _).ι).1 ?_))
    (hΦ.isEquivalence_edge h hx hy)
  rw [Category.assoc, restrictTo_ι, restrictTo_ι_assoc, restrictTo_ι, op_comp, Φ.map_comp]

end Supplements

end
