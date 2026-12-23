import Canon.Lemmas.CategoryTheory.Monoidal.PushTriangles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PushColours

/-!
# Raising the bound for the poles

On a curve the sheaf of sections with poles of order at most `n + 1` at a point differs from that
for `n` by a sheaf supported at the point.  This file carries the triangle along pullback and
pushforward.  So colours for different bounds for the poles differ by finitely many coefficients.

## Main definitions

* `SatakeTheory.CoarseFunctor.PoleVectors.HasSteps`: the triangles.
* `SatakeTheory.CoarseFunctor.pushCoef`: the coefficients of the pushforwards.

## Main results

* `SatakeTheory.CoarseFunctor.exists_distinguished_poles`: the coefficients between two bounds.
* `SatakeTheory.CoarseFunctor.PolarColours.hasSteps_ofPush`: the steps of the colours.
-/

universe v₁ v₂ w v u u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory Limits Pretriangulated

section Steps

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Preadditive D] {G : C ⥤ D} [G.LaxMonoidal] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Raising the bound for the poles** by one adds the leading coefficient, the value of a given
vector. -/
def PoleVectors.HasSteps (P : PoleVectors G) {s : C} (u : 𝟙_ D ⟶ G.obj s) : Prop :=
  ∀ {n m : ℤ} (h : n + 1 = m), ∃ (f : s ⟶ P.obj m) (r : _),
    u ≫ G.map f = P.coef m (-m) ∧ Triangle.mk f (P.incl (h ▸ Int.le_add_one le_rfl)) r ∈
      distTriang C

variable {B : Type*} [Category* B] [MonoidalCategory B] {Q : B ⥤ C} [Q.Monoidal] {G' : B ⥤ D}
  [G'.LaxMonoidal] (τ : G' ⟶ Q ⋙ G) [NatTrans.IsMonoidal τ] [Preadditive B] [HasZeroObject B]
  [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] [Q.CommShift ℤ]
  [Q.IsTriangulated]

/-- Steps are kept by pullback. -/
theorem PoleVectors.HasSteps.map {P : PoleVectors G'} {s : B} {u : 𝟙_ D ⟶ G'.obj s}
    (h : P.HasSteps u) : (P.map τ).HasSteps (u ≫ τ.app s) := fun h' => by
  obtain ⟨f, r, hf, hT⟩ := h h'
  refine ⟨Q.map f, _, ?_, Q.map_distinguished _ hT⟩
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (τ.naturality f).symm).trans
    ((Category.assoc _ _ _).symm.trans ?_))
  rw [hf]
  rfl

end Steps

section Push

open GradedSystem CartesianMonoidalCategory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {S : Type u₁} [Category.{v₁} S]
  {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] [∀ A, Preadditive (𝒜 A)] [∀ A, Linear k (𝒜 A)]
  {F : TensorPullback 𝒜} [CartesianMonoidalCategory S] [BraidedCategory S] {U E : S} [MonObj U]
  [IsCommMonObj U] {d : E ⟶ U} {D : Type v} [Category.{w} D] {E' : D ⥤ 𝒜 U} [E'.IsEquivalence]
  [HasConvolution F U]

attribute [local instance] Hom.monoid Hom.commMonoid

variable (hE : ∀ c : 𝒜 E, HasPush F d c E') {p : 𝟙_ S ⟶ E} (w : p ≫ d = 1)
  (R : RepresentationVectors (F.map p) k H) (P : PoleVectors (F.map p))

/-- The coefficients of the pushforwards, for all integral bounds for the poles. -/
def pushCoef {V : FDComod.{u, u} k H} (ξ : Module.Dual k V) (m i : ℤ) :
    letI := convolution F E'
    𝟙_ D ⟶ (pushFunctor hE).obj (R.obj V ⊗ P.obj m) :=
  (hE _).coeff w (vectorMul (F.map p) (R.vector V ξ) (P.coef m i))

variable {R P}

theorem pushCoef_comp {V : FDComod.{u, u} k H} (ξ : Module.Dual k V) {n m : ℤ} (h : n ≤ m)
    (i : ℤ) :
    letI := convolution F E'
    pushCoef hE w R P ξ m i ≫ (pushFunctor hE).map (R.obj V ◁ P.incl h) =
      pushCoef hE w R P ξ n i :=
  (coeff_comp_pushFunctor_map hE w _ (R.obj V ◁ P.incl h)).trans (congrArg ((hE _).coeff w)
    ((vectorMul_whiskerLeft _ _ _).trans (congrArg (vectorMul _ _) (P.coef_incl h i))))

variable [HasZeroObject (𝒜 E)] [HasShift (𝒜 E) ℤ] [∀ n : ℤ, (shiftFunctor (𝒜 E) n).Additive]
  [Pretriangulated (𝒜 E)] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasFiniteBiproducts D]
  [(E' ⋙ F.map d).CommShift ℤ] [(E' ⋙ F.map d).IsTriangulated]
  [∀ M : 𝒜 E, (tensorLeft M).CommShift ℤ] [∀ M : 𝒜 E, (tensorLeft M).IsTriangulated]

variable {s : 𝒜 E} {u : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj s} (hP : P.HasSteps u) {r : ℕ}
  {V : FDComod.{u, u} k H} (b : Module.Basis (Fin r) k V) (hu : ∀ N : D,
    Function.Bijective fun (φ : R.obj V ⊗ s ⟶ (F.map d).obj (E'.obj N)) i =>
      vectorMul (F.map p) (R.vector V (b.coord i)) u ≫ (F.map p).map φ)

include hP hu

/-- Raising the bound for the poles by one. -/
theorem exists_distinguished_step {n m : ℤ} (h : n + 1 = m) :
    letI := convolution F E'
    ∃ δ, Triangle.mk (biproduct.desc fun i => pushCoef hE w R P (b.coord i) m (-m))
      ((pushFunctor hE).map (R.obj V ◁ P.incl (h ▸ Int.le_add_one le_rfl))) δ ∈ distTriang D := by
  obtain ⟨f, r, hf, hT⟩ := hP h
  have h := exists_distinguished_coeff hE w ((tensorLeft (R.obj V)).map_distinguished _ hT) hu
  have h' := funext fun i => congrArg ((hE _).coeff w)
    ((vectorMul_whiskerLeft (R.vector V (b.coord i)) u f).trans (congrArg (vectorMul _ _) hf))
  let := convolution F E'
  exact cast (congrArg (fun g => ∃ δ, Triangle.mk (biproduct.desc g) _ δ ∈ distTriang D) h') h

/-- **Sections with different bounds for the poles** differ by finitely many coefficients. -/
theorem exists_distinguished_poles [IsTriangulated D] {m n : ℤ} (h : -m ≤ n) :
    letI := convolution F E'
    ∃ δ, Triangle.mk (biproduct.desc fun i : Fin r × Set.Ico (-m) n =>
      pushCoef hE w R P (b.coord i.1) m i.2)
        ((pushFunctor hE).map (R.obj V ◁ P.incl (neg_le.1 h))) δ ∈ distTriang D := by
  let := convolution F E'
  obtain ⟨l, hl⟩ := Int.le.dest h
  induction l generalizing m with
  | zero =>
    obtain rfl : m = -n := by omega
    have : IsEmpty (Fin r × Set.Ico (- -n) n) := ⟨fun i => by have := i.2.2; simp at this⟩
    rw [P.incl_self, whiskerLeft_id, CategoryTheory.Functor.map_id]
    have := exists_distinguished_desc (a := 𝟙_ D) (ι := Fin r × Set.Ico (- -n) n) (j := isEmptyElim)
      (fun N => ⟨fun _ _ _ => (isZero_zero D).eq_of_src _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩)
      (contractible_distinguished₁ ((pushFunctor hE).obj (R.obj V ⊗ P.obj (-n))))
    convert! this
  | succ l ih =>
    obtain ⟨δ, hT⟩ := exists_distinguished_step hE w hP b hu (sub_add_cancel m 1)
    obtain ⟨δ', hT'⟩ := ih (m := m - 1) (by omega) (by omega)
    let e : Fin r ⊕ (Fin r × Set.Ico (-(m - 1)) n) → Fin r × Set.Ico (-m) n :=
      Sum.elim (fun i => (i, ⟨-m, le_rfl, by omega⟩))
        fun i => (i.1, ⟨i.2, by have := i.2.2.1; omega, i.2.2.2⟩)
    have he : Function.Bijective e := by
      refine ⟨?_, fun ⟨i, j, hj, hj'⟩ => ?_⟩
      · rintro (i | ⟨i, j, hj⟩) (i' | ⟨i', j', hj'⟩) h
        all_goals
          have h₁ : _ = i' := congrArg (·.1) h
          have h₂ := congrArg (fun x => (x.2 : ℤ)) h
          dsimp only [e, Sum.elim_inl, Sum.elim_inr] at h₁ h₂
        · rw [h₁]
        · have := hj'.1
          omega
        · have := hj.1
          omega
        · subst h₁ h₂
          rfl
      · by_cases h : j = -m
        · exact ⟨.inl i, Prod.ext rfl (Subtype.ext h.symm)⟩
        · exact ⟨.inr (i, ⟨j, by omega, hj'⟩), rfl⟩
    have h' := funext fun i : Fin r × Set.Ico (-(m - 1)) n =>
      (pushCoef_comp hE w (R := R) (P := P) (b.coord i.1) (Int.sub_le_self m zero_le_one) i.2).symm
    rw [← P.incl_comp (m := m - 1) (by omega) (by omega), MonoidalCategory.whiskerLeft_comp,
      Functor.map_comp]
    exact exists_distinguished_desc_comp he hT
      (cast (congrArg (fun g => Triangle.mk (biproduct.desc g) _ δ' ∈ distTriang D) h') hT')

variable [∀ A, MonoidalPreadditive (𝒜 A)] [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive]
  [∀ {A B : S} (f : A ⟶ B), (F.map f).Linear k] [Linear k D] [E'.Additive] [E'.Linear k]

/-- **Raising the bound for the poles** of colours. -/
theorem PolarColours.hasSteps_ofPush (hd : d * d = d) :
    letI := convolution F E'
    (ofPush hE w hd R P).HasSteps b := by
  let := convolution F E'
  intro m
  obtain ⟨δ, hT⟩ := exists_distinguished_step hE w hP b hu (Nat.cast_succ m).symm
  exact ⟨_, δ, fun i ξ => pushCoef_comp hE w ξ _ i, hT⟩

end Push

end SatakeTheory.CoarseFunctor

end
