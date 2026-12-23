import Canon.Other.Proofs.Lemmas.Category.Coend.Gluing.Crossing

/-!
# Pattern algebras are determined by their patterns

Two handles are in exactly one of the six positions, so a pattern prescribes at most one crossing
for each pair. Products of the copies are then rewritten in increasing order by maps which do not
depend on the algebra, the identification of the increasing products makes the algebra of a pattern
universal, and two algebras of one pattern are isomorphic.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj

noncomputable section

namespace Canon

universe v u

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n)

theorem isLinked_or_isNested_or_isUnlinked {i j : Fin n} (h : i ≠ j) :
    P.IsLinked i j ∨ P.IsLinked j i ∨ P.IsNested i j ∨ P.IsNested j i ∨ P.IsUnlinked i j ∨
      P.IsUnlinked j i := by
  have hi := P.lt i
  have hj := P.lt j
  have h₁ : P.fst i ≠ P.fst j := fun e => h (congrArg Prod.fst (P.place.injective e))
  have h₂ : P.snd i ≠ P.snd j := fun e => h (congrArg Prod.fst (P.place.injective e))
  have h₃ : P.fst i ≠ P.snd j := fun e => h (congrArg Prod.fst (P.place.injective e))
  have h₄ : P.snd i ≠ P.fst j := fun e => h (congrArg Prod.fst (P.place.injective e))
  simp only [IsLinked, IsNested, IsUnlinked, fst, snd] at *
  omega

theorem isLinked_excludes {i j : Fin n} (h : P.IsLinked i j) :
    ¬P.IsLinked j i ∧ ¬P.IsNested i j ∧ ¬P.IsNested j i ∧ ¬P.IsUnlinked i j ∧
      ¬P.IsUnlinked j i := by
  have hi := P.lt i
  have hj := P.lt j
  simp only [IsLinked, IsNested, IsUnlinked, fst, snd] at *
  omega

theorem isNested_excludes {i j : Fin n} (h : P.IsNested i j) :
    ¬P.IsLinked i j ∧ ¬P.IsLinked j i ∧ ¬P.IsNested j i ∧ ¬P.IsUnlinked i j ∧
      ¬P.IsUnlinked j i := by
  have hi := P.lt i
  have hj := P.lt j
  simp only [IsLinked, IsNested, IsUnlinked, fst, snd] at *
  omega

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A pattern prescribes at most one crossing for two handles. -/
theorem IsCrossing.unique {P : GluingPattern n} {F : CoendAlgebra C} {i j : Fin n}
    {X Y : F.pt ⊗ F.pt ⟶ F.pt ⊗ F.pt} (hX : P.IsCrossing F i j X)
    (hY : P.IsCrossing F i j Y) : X = Y := by
  rcases hX with ⟨h, L, hL, rfl⟩ | ⟨h, L, hL, rfl⟩ | ⟨h, L, hL, rfl⟩ | ⟨h, L, hL, rfl⟩ | ⟨h, rfl⟩ |
    ⟨h, rfl⟩ <;>
  rcases hY with ⟨h', M, hM, rfl⟩ | ⟨h', M, hM, rfl⟩ | ⟨h', M, hM, rfl⟩ | ⟨h', M, hM, rfl⟩ |
    ⟨h', rfl⟩ | ⟨h', rfl⟩
  all_goals first
    | rfl
    | (rw [hL.unique hM]; done)
    | (exfalso
       have := P.lt i
       have := P.lt j
       simp only [IsLinked, IsNested, IsUnlinked, fst, snd] at h h'
       omega)

end GluingPattern

namespace OrderedProduct

section Ordered

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} {a : Mon C}

theorem orderedProd_succ {n : ℕ} (e : Fin (n + 1) → (X ⟶ a.X)) :
    orderedProd a e = (e 0 ⊗ₘ orderedProd a fun i => e i.succ) ≫ μ[a.X] :=
  rfl

/-- A map of algebras carries an increasing product to the increasing product. -/
theorem orderedProd_comp {b : Mon C} (g : a.X ⟶ b.X) [IsMonHom g] :
    ∀ {n : ℕ} (e : Fin n → (X ⟶ a.X)),
      orderedProd a e ≫ g = orderedProd b fun i => e i ≫ g
  | 0, _ => IsMonHom.one_hom g
  | _ + 1, e => by
    dsimp only [tensorPow_succ, orderedProd_succ]
    rw [Category.assoc, IsMonHom.mul_hom,
      tensorHom_comp_tensorHom_assoc, orderedProd_comp g fun i => e i.succ]

/-- A product of three factors, the first two multiplied first. -/
theorem assoc_mul {P Q R : C} (p : P ⟶ a.X) (q : Q ⟶ a.X) (r : R ⟶ a.X) :
    (((p ⊗ₘ q) ≫ μ[a.X]) ⊗ₘ r) ≫ μ[a.X] =
      (α_ P Q R).hom ≫ (p ⊗ₘ (q ⊗ₘ r) ≫ μ[a.X]) ≫ μ[a.X] := by
  rw [← Category.comp_id r, ← tensorHom_comp_tensorHom, Category.assoc, tensorHom_id,
    MonObj.mul_assoc, associator_naturality_assoc]
  congr 1
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.comp_id]

/-- A product of three factors, the last two multiplied first. -/
theorem assoc_mul' {P Q R : C} (p : P ⟶ a.X) (q : Q ⟶ a.X) (r : R ⟶ a.X) :
    (p ⊗ₘ (q ⊗ₘ r) ≫ μ[a.X]) ≫ μ[a.X] =
      (α_ P Q R).inv ≫ (((p ⊗ₘ q) ≫ μ[a.X]) ⊗ₘ r) ≫ μ[a.X] := by
  rw [assoc_mul, Iso.inv_hom_id_assoc]

theorem unit_mul {Q : C} (q : Q ⟶ a.X) : (η[a.X] ⊗ₘ q) ≫ μ[a.X] = (λ_ Q).hom ≫ q := by
  rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]

theorem mul_unit {Q : C} (q : Q ⟶ a.X) : (q ⊗ₘ η[a.X]) ≫ μ[a.X] = (ρ_ Q).hom ≫ q := by
  rw [tensorHom_def, Category.assoc, MonObj.mul_one, rightUnitor_naturality]

end Ordered

section Unique

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {F a b : Mon C}

/-- Exchange relations between families of algebra maps, the same in two algebras. -/
def SameExchange {n : ℕ} (e : Fin n → (F ⟶ a)) (f : Fin n → (F ⟶ b)) : Prop :=
  ∀ i j, i < j → ∃ X : F.X ⊗ F.X ⟶ F.X ⊗ F.X,
    ((e j).hom ⊗ₘ (e i).hom) ≫ μ[a.X] = X ≫ ((e i).hom ⊗ₘ (e j).hom) ≫ μ[a.X] ∧
    ((f j).hom ⊗ₘ (f i).hom) ≫ μ[b.X] = X ≫ ((f i).hom ⊗ₘ (f j).hom) ≫ μ[b.X]

/-- The unit in terms of the increasing products. -/
theorem exists_unit_eq : ∀ {n : ℕ} (e : Fin n → (F ⟶ a)) (f : Fin n → (F ⟶ b)),
    ∃ U : 𝟙_ C ⟶ tensorPow F.X n, η[a.X] = U ≫ orderedProd a (fun i => (e i).hom) ∧
      η[b.X] = U ≫ orderedProd b (fun i => (f i).hom)
  | 0, _, _ => ⟨𝟙 _, (Category.id_comp _).symm, (Category.id_comp _).symm⟩
  | n + 1, e, f => by
    obtain ⟨U, ha, hb⟩ := exists_unit_eq (fun i => e i.succ) (fun i => f i.succ)
    refine ⟨(λ_ _).inv ≫ (η[F.X] ⊗ₘ U), ?_, ?_⟩
    · dsimp only [tensorPow_succ, orderedProd_succ]
      rw [Category.assoc, tensorHom_comp_tensorHom_assoc, IsMonHom.one_hom, ← ha,
        unit_mul, Iso.inv_hom_id_assoc]
    · dsimp only [tensorPow_succ, orderedProd_succ]
      rw [Category.assoc, tensorHom_comp_tensorHom_assoc, IsMonHom.one_hom, ← hb,
        unit_mul, Iso.inv_hom_id_assoc]

/-- One copy in terms of the increasing products. -/
theorem exists_incl_eq : ∀ {n : ℕ} (e : Fin n → (F ⟶ a)) (f : Fin n → (F ⟶ b)) (i : Fin n),
    ∃ J : F.X ⟶ tensorPow F.X n, (e i).hom = J ≫ orderedProd a (fun i => (e i).hom) ∧
      (f i).hom = J ≫ orderedProd b (fun i => (f i).hom)
  | 0, _, _, i => i.elim0
  | n + 1, e, f, i => by
    induction i using Fin.cases with
    | zero =>
      obtain ⟨U, ha, hb⟩ := exists_unit_eq (fun i => e i.succ) (fun i => f i.succ)
      refine ⟨(ρ_ F.X).inv ≫ (𝟙 F.X ⊗ₘ U), ?_, ?_⟩
      · dsimp only [tensorPow_succ, orderedProd_succ]
        rw [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          ← ha, mul_unit, Iso.inv_hom_id_assoc]
      · dsimp only [tensorPow_succ, orderedProd_succ]
        rw [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          ← hb, mul_unit, Iso.inv_hom_id_assoc]
    | succ j =>
      obtain ⟨J, ha, hb⟩ := exists_incl_eq (fun i => e i.succ) (fun i => f i.succ) j
      refine ⟨(λ_ F.X).inv ≫ (η[F.X] ⊗ₘ J), ?_, ?_⟩
      · dsimp only [tensorPow_succ, orderedProd_succ]
        rw [Category.assoc, tensorHom_comp_tensorHom_assoc, IsMonHom.one_hom,
          ← ha, unit_mul, Iso.inv_hom_id_assoc]
      · dsimp only [tensorPow_succ, orderedProd_succ]
        rw [Category.assoc, tensorHom_comp_tensorHom_assoc, IsMonHom.one_hom,
          ← hb, unit_mul, Iso.inv_hom_id_assoc]

/-- One copy times an increasing product is put in increasing order by a map which is the same in
both algebras. -/
theorem exists_insert_eq : ∀ {n : ℕ} (e : Fin n → (F ⟶ a)) (f : Fin n → (F ⟶ b)),
    SameExchange e f → ∀ i : Fin n, ∃ R : F.X ⊗ tensorPow F.X n ⟶ tensorPow F.X n,
      ((e i).hom ⊗ₘ orderedProd a fun i => (e i).hom) ≫ μ[a.X] =
          R ≫ orderedProd a (fun i => (e i).hom) ∧
        ((f i).hom ⊗ₘ orderedProd b fun i => (f i).hom) ≫ μ[b.X] =
          R ≫ orderedProd b (fun i => (f i).hom)
  | 0, _, _, _, i => i.elim0
  | n + 1, e, f, hef, i => by
    induction i using Fin.cases with
    | zero =>
      refine ⟨(α_ F.X F.X (tensorPow F.X n)).inv ≫ μ[F.X] ▷ tensorPow F.X n, ?_, ?_⟩
      · dsimp only [tensorPow_succ, orderedProd_succ]
        rw [assoc_mul', ← IsMonHom.mul_hom, Category.assoc, ← tensorHom_id,
          tensorHom_comp_tensorHom_assoc, Category.id_comp]
      · dsimp only [tensorPow_succ, orderedProd_succ]
        rw [assoc_mul', ← IsMonHom.mul_hom, Category.assoc, ← tensorHom_id,
          tensorHom_comp_tensorHom_assoc, Category.id_comp]
    | succ j =>
      obtain ⟨X, hXa, hXb⟩ := hef 0 j.succ (Fin.succ_pos j)
      obtain ⟨R, hRa, hRb⟩ := exists_insert_eq (fun i => e i.succ) (fun i => f i.succ)
        (fun p q h => hef p.succ q.succ (Fin.succ_lt_succ_iff.2 h)) j
      refine ⟨(α_ F.X F.X (tensorPow F.X n)).inv ≫ X ▷ tensorPow F.X n ≫
        (α_ F.X F.X (tensorPow F.X n)).hom ≫ F.X ◁ R, ?_, ?_⟩
      · dsimp only [tensorPow_succ, orderedProd_succ]
        rw [assoc_mul', hXa, ← Category.id_comp (orderedProd a _),
          ← tensorHom_comp_tensorHom, Category.assoc, assoc_mul, tensorHom_id, hRa]
        simp only [Category.assoc, Category.id_comp]
        rw [whiskerLeft_comp_tensorHom_assoc]
      · dsimp only [tensorPow_succ, orderedProd_succ]
        rw [assoc_mul', hXb, ← Category.id_comp (orderedProd b _),
          ← tensorHom_comp_tensorHom, Category.assoc, assoc_mul, tensorHom_id, hRb]
        simp only [Category.assoc, Category.id_comp]
        rw [whiskerLeft_comp_tensorHom_assoc]

/-- A product of some of the copies times an increasing product is put in increasing order by a map
which is the same in both algebras. -/
theorem exists_prod_eq {n : ℕ} (e : Fin n → (F ⟶ a)) (f : Fin n → (F ⟶ b))
    (h : SameExchange e f) : ∀ {m : ℕ} (σ : Fin m → Fin n),
    ∃ R : tensorPow F.X m ⊗ tensorPow F.X n ⟶ tensorPow F.X n,
      (orderedProd a (fun i => (e (σ i)).hom) ⊗ₘ orderedProd a fun i => (e i).hom) ≫ μ[a.X] =
          R ≫ orderedProd a (fun i => (e i).hom) ∧
        (orderedProd b (fun i => (f (σ i)).hom) ⊗ₘ orderedProd b fun i => (f i).hom) ≫ μ[b.X] =
          R ≫ orderedProd b (fun i => (f i).hom)
  | 0, _ => ⟨(λ_ _).hom, unit_mul _, unit_mul _⟩
  | m + 1, σ => by
    obtain ⟨R, ha, hb⟩ := exists_prod_eq e f h (m := m) fun i => σ i.succ
    obtain ⟨R₀, ha₀, hb₀⟩ := exists_insert_eq e f h (σ 0)
    refine ⟨(α_ F.X (tensorPow F.X m) (tensorPow F.X n)).hom ≫ F.X ◁ R ≫ R₀, ?_, ?_⟩
    · dsimp only [tensorPow_succ, orderedProd_succ]
      rw [assoc_mul, ha, Category.assoc, Category.assoc, ← ha₀,
        whiskerLeft_comp_tensorHom_assoc]
    · dsimp only [tensorPow_succ, orderedProd_succ]
      rw [assoc_mul, hb, Category.assoc, Category.assoc, ← hb₀,
        whiskerLeft_comp_tensorHom_assoc]

end Unique

end OrderedProduct

open OrderedProduct

namespace IsPatternAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {n : ℕ}
  {P : GluingPattern n} {F : CoendAlgebra C} {a b : Mon C} {e : Fin n → (F.toMon ⟶ a)}
  {f : Fin n → (F.toMon ⟶ b)}

/-- The algebra of a pattern is universal among algebras with copies exchanged by the crossings of
the pattern. -/
theorem exists_desc (ha : IsPatternAlgebra P F a e) (f : Fin n → (F.toMon ⟶ b))
    (hf : ∀ i j, i < j → ∃ X, P.IsCrossing F i j X ∧
      ((f j).hom ⊗ₘ (f i).hom) ≫ μ[b.X] = X ≫ ((f i).hom ⊗ₘ (f j).hom) ≫ μ[b.X]) :
    ∃! g : a ⟶ b, ∀ i, e i ≫ g = f i := by
  have hef : SameExchange e f := fun i j hij => by
    obtain ⟨X, hX, hXa⟩ := ha.exchange i j hij
    obtain ⟨Y, hY, hYb⟩ := hf i j hij
    exact ⟨X, hXa, (hX.unique hY) ▸ hYb⟩
  obtain ⟨U, hUa, hUb⟩ := exists_unit_eq e f
  obtain ⟨R, hRa, hRb⟩ := exists_prod_eq e f hef id
  have : IsIso (orderedProd a fun i => (e i).hom) := ha.isIso_orderedProd
  let φ : a.X ⟶ b.X := inv (orderedProd a fun i => (e i).hom) ≫
    orderedProd b fun i => (f i).hom
  have hφ : orderedProd a (fun i => (e i).hom) ≫ φ = orderedProd b fun i => (f i).hom := by
    simp [φ]
  have : IsMonHom φ :=
    { one_hom := by rw [hUa, Category.assoc, hφ, ← hUb]
      mul_hom := by
        rw [← cancel_epi (orderedProd a (fun i => (e i).hom) ⊗ₘ
          orderedProd a (fun i => (e i).hom)), ← Category.assoc]
        simp only [id] at hRa hRb
        rw [hRa, Category.assoc, hφ, tensorHom_comp_tensorHom_assoc, hφ, ← hRb] }
  refine ⟨Mon.Hom.mk φ, fun i => Mon.Hom.ext ?_, fun g hg => Mon.Hom.ext ?_⟩
  · obtain ⟨J, hJa, hJb⟩ := exists_incl_eq e f i
    show (e i).hom ≫ φ = (f i).hom
    rw [hJa, Category.assoc, hφ, ← hJb]
  · rw [← cancel_epi (orderedProd a fun i => (e i).hom), hφ, orderedProd_comp g.hom]
    exact congrArg _ (funext fun i => congrArg Mon.Hom.hom (hg i))

/-- Two algebras of one pattern are isomorphic compatibly with the copies. -/
theorem exists_iso (ha : IsPatternAlgebra P F a e) (hb : IsPatternAlgebra P F b f) :
    ∃ φ : a ≅ b, ∀ i, e i ≫ φ.hom = f i := by
  obtain ⟨g, hg, -⟩ := ha.exists_desc f hb.exchange
  obtain ⟨g', hg', -⟩ := hb.exists_desc e ha.exchange
  refine ⟨⟨g, g', ?_, ?_⟩, hg⟩
  · exact (ha.exists_desc e ha.exchange).unique
      (fun i => by rw [reassoc_of% (hg i), hg' i]) fun i => Category.comp_id _
  · exact (hb.exists_desc f hb.exchange).unique
      (fun i => by rw [reassoc_of% (hg' i), hg i]) fun i => Category.comp_id _

end IsPatternAlgebra

end Canon

end
