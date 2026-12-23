import Canon.Models.SingularCupGraded


universe u

noncomputable section

open CategoryTheory Opposite TopPair AlgebraicTopology Simplicial SingularExcision
  SingularCohomology

namespace SingularCup

namespace Reversal

def revTop (n : ℕ) : SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
  TopCat.ofHom ⟨fun x => ULift.up (stdSimplex.map Fin.rev x.down),
    continuous_uliftUp.comp ((stdSimplex.continuous_map _).comp continuous_uliftDown)⟩

theorem revTop_comm {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    revTop.{u} m ≫ SimplexCategory.toTop.map f =
      SimplexCategory.toTop.map (SimplexCategory.rev.map f) ≫ revTop n := by
  ext x
  apply ULift.ext
  change stdSimplex.map _ (stdSimplex.map Fin.rev x.down) =
    stdSimplex.map Fin.rev (stdSimplex.map _ x.down)
  refine (stdSimplex.map_comp_apply _ _ _).trans
    (Eq.trans ?_ (stdSimplex.map_comp_apply _ _ _).symm)
  congr 1
  funext i
  exact (Fin.rev_rev _).symm.trans (congrArg Fin.rev (SimplexCategory.rev_map_apply f i).symm)

def revSimplex (X : TopCat.{u}) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X) _⦋n⦌ :=
  ULift.up (revTop n ≫ σ.down)

theorem revSimplex_map (X : TopCat.{u}) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    revSimplex X ((TopCat.toSSet.obj X).map f.op σ) =
      (TopCat.toSSet.obj X).map (SimplexCategory.rev.map f).op (revSimplex X σ) := by
  apply ULift.ext
  change revTop m ≫ SimplexCategory.toTop.map f ≫ σ.down =
    SimplexCategory.toTop.map (SimplexCategory.rev.map f) ≫ revTop n ≫ σ.down
  rw [← Category.assoc, revTop_comm, Category.assoc]

theorem rev_subinterval_back (p q : ℕ) :
    SimplexCategory.rev.map (SimplexCategory.subinterval q p (by omega) : ⦋p⦌ ⟶ ⦋p + q⦌) =
      SimplexCategory.subinterval 0 p (by omega) := by
  ext i
  rw [SimplexCategory.rev_map_apply, Fin.val_rev]
  change p + q + 1 - ((Fin.rev (n := p + 1) i).1 + q + 1) = i.1 + 0
  have hi : i.1 < p + 1 := i.2
  rw [Fin.val_rev]
  omega

theorem rev_subinterval_front (p q : ℕ) :
    SimplexCategory.rev.map (SimplexCategory.subinterval 0 q (by omega) : ⦋q⦌ ⟶ ⦋p + q⦌) =
      SimplexCategory.subinterval p q le_rfl := by
  ext i
  rw [SimplexCategory.rev_map_apply, Fin.val_rev]
  change p + q + 1 - ((Fin.rev (n := q + 1) i).1 + 0 + 1) = i.1 + p
  have hi : i.1 < q + 1 := i.2
  rw [Fin.val_rev]
  omega

variable (R : Type u) [CommRing R]

def eps (n : ℕ) : R :=
  Nat.rec 1 (fun k e => (-1) ^ (k + 1) * e) n

theorem eps_zero : eps R 0 = 1 := rfl

theorem eps_succ (n : ℕ) : eps R (n + 1) = (-1) ^ (n + 1) * eps R n := rfl

theorem eps_add (p q : ℕ) : eps R (p + q) = (-1) ^ (p * q) * eps R p * eps R q := by
  induction q with
  | zero => simp [eps_zero]
  | succ q ih =>
    rw [← add_assoc, eps_succ, ih, eps_succ, Nat.mul_succ, pow_add, pow_add, pow_add]
    ring

def revCochain (X : TopCat.{u}) (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    (TopCat.toSSet.obj X) _⦋n⦌ → R :=
  fun σ => eps R n * c (revSimplex X σ)

def swapCup (X : TopCat.{u}) (p q : ℕ) (b : (TopCat.toSSet.obj X) _⦋q⦌ → R)
    (a : (TopCat.toSSet.obj X) _⦋p⦌ → R) : (TopCat.toSSet.obj X) _⦋p + q⦌ → R :=
  fun σ => b ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 q (by omega)).op σ) *
    a ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval q p (by omega)).op σ)

theorem revCochain_cup (X : TopCat.{u}) (p q : ℕ) (a : (TopCat.toSSet.obj X) _⦋p⦌ → R)
    (b : (TopCat.toSSet.obj X) _⦋q⦌ → R) :
    revCochain R X (p + q) (singularCupProduct X a b) =
      (-1 : R) ^ (p * q) • swapCup R X p q (revCochain R X q b) (revCochain R X p a) := by
  funext σ
  simp only [revCochain, swapCup, singularCupProduct, Pi.smul_apply, smul_eq_mul]
  rw [← rev_subinterval_back p q, ← rev_subinterval_front p q, ← revSimplex_map,
    ← revSimplex_map, eps_add]
  ring

theorem revCochain_coboundary (X : TopCat.{u}) (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    revCochain R X (n + 1) (singularCochainCoboundary R R X n c) =
      singularCochainCoboundary R R X n (revCochain R X n c) := by
  funext σ
  simp only [revCochain, singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, Pi.smul_apply, LinearMap.funLeft_apply, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
  simp only [revSimplex_map, SimplexCategory.rev_map_δ]
  conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
  simp only [Fin.revPerm_apply]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : (x.rev : ℕ) + x = n + 1 := by
    rw [Fin.val_rev]
    omega
  have hr : (-1 : R) ^ (x.rev : ℕ) = (-1) ^ (n + 1) * (-1) ^ (x : ℕ) := by
    rw [← hx, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  have hs : ((-1 : R) ^ (n + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have aux : ∀ s t e v C : R, s ^ 2 = 1 → s * e * (t * (s * v * C)) = t * (v * (e * C)) :=
    fun s t e v C h => by linear_combination (t * e * v * C) * h
  rw [eps_succ, hr]
  exact aux _ _ _ _ _ hs

theorem range_revSimplex (X : TopCat.{u}) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    Set.range (X.toSSetObjEquiv _ (revSimplex X σ)) ⊆ Set.range (X.toSSetObjEquiv _ σ) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨stdSimplex.map Fin.rev x, rfl⟩

theorem revCochain_mem (X : TopCat.{u}) (A : Set X) (n : ℕ)
    (z : (TopCat.toSSet.obj X) _⦋n⦌ → R) (hz : z ∈ relativeSingularCocycles R R X {A} n) :
    revCochain R X n z ∈ relativeSingularCocycles R R X {A} n := by
  obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.1 hz
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · have h := hz1
    simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.proj_apply, Set.mem_singleton_iff, exists_eq_left] at h ⊢
    intro σ hσ
    show eps R n * z (revSimplex X σ) = 0
    rw [h _ ((range_revSimplex X σ).trans hσ), mul_zero]
  · have h : singularCochainCoboundary R R X n z = 0 := hz2
    show singularCochainCoboundary R R X n (revCochain R X n z) = 0
    rw [← revCochain_coboundary, h]
    funext σ
    simp [revCochain]

def act (X : TopCat.{u}) {m n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (g : Fin (m + 1) → Fin (n + 1)) : (TopCat.toSSet.obj X) _⦋m⦌ :=
  ULift.up (TopCat.ofHom ⟨fun x => ULift.up (stdSimplex.map g x.down),
    continuous_uliftUp.comp ((stdSimplex.continuous_map _).comp continuous_uliftDown)⟩ ≫ σ.down)

theorem revSimplex_eq_act (X : TopCat.{u}) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    revSimplex X σ = act X σ Fin.rev := rfl

theorem act_act (X : TopCat.{u}) {l m n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (g : Fin (m + 1) → Fin (n + 1)) (h : Fin (l + 1) → Fin (m + 1)) :
    act X (act X σ g) h = act X σ (g ∘ h) := by
  refine ULift.ext _ _ (TopCat.ext fun x => ?_)
  exact congrArg (ConcreteCategory.hom (σ.down : _ ⟶ X))
    (ULift.ext _ _ (stdSimplex.map_comp_apply h g x.down))

theorem map_act (X : TopCat.{u}) {l m n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (g : Fin (m + 1) → Fin (n + 1)) (f : ⦋l⦌ ⟶ ⦋m⦌) :
    (TopCat.toSSet.obj X).map f.op (act X σ g) = act X σ (g ∘ f.toOrderHom) := by
  refine ULift.ext _ _ (TopCat.ext fun x => ?_)
  exact congrArg (ConcreteCategory.hom (σ.down : _ ⟶ X))
    (ULift.ext _ _ (stdSimplex.map_comp_apply _ g x.down))

theorem act_id (X : TopCat.{u}) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    act X σ id = σ := by
  refine ULift.ext _ _ (TopCat.ext fun x => ?_)
  exact congrArg (ConcreteCategory.hom (σ.down : _ ⟶ X))
    (ULift.ext _ _ (stdSimplex.map_id_apply x.down))

theorem range_act (X : TopCat.{u}) {m n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (g : Fin (m + 1) → Fin (n + 1)) :
    Set.range (X.toSSetObjEquiv _ (act X σ g)) ⊆ Set.range (X.toSSetObjEquiv _ σ) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨stdSimplex.map g x, rfl⟩

def relCast (X : TopCat.{u}) (A : Set X) {N N' : ℕ} (e : N = N') :
    relativeSingularCohomology R R X {A} N → relativeSingularCohomology R R X {A} N' :=
  fun c => e ▸ c

theorem relCast_mk (X : TopCat.{u}) (A : Set X) {N N' : ℕ} (e : N = N')
    (z : relativeSingularCocycles R R X {A} N) (z' : relativeSingularCocycles R R X {A} N')
    (h : ∀ σ, (z' : (TopCat.toSSet.obj X) _⦋N'⦌ → R) σ =
      (z : (TopCat.toSSet.obj X) _⦋N⦌ → R)
        ((TopCat.toSSet.obj X).map (eqToHom (congrArg (fun k => ⦋k⦌) e)).op σ)) :
    relCast R X A e (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' := by
  subst e
  have : z' = z := Subtype.ext (funext fun σ => by
    rw [h σ]
    simp)
  subst this
  rfl

theorem map_eqToHom (X : TopCat.{u}) {N N' l : ℕ} (e : N = N') (f : ⦋l⦌ ⟶ ⦋N⦌)
    (f' : ⦋l⦌ ⟶ ⦋N'⦌) (hf : ∀ i, (f.toOrderHom i : ℕ) = (f'.toOrderHom i : ℕ))
    (σ : (TopCat.toSSet.obj X) _⦋N'⦌) :
    (TopCat.toSSet.obj X).map f.op
        ((TopCat.toSSet.obj X).map (eqToHom (congrArg (fun k => ⦋k⦌) e)).op σ) =
      (TopCat.toSSet.obj X).map f'.op σ := by
  subst e
  have : f = f' := by
    ext i
    exact hf i
  subst this
  simp

theorem swapCup_eq (X : TopCat.{u}) (p q : ℕ) (b : (TopCat.toSSet.obj X) _⦋q⦌ → R)
    (a : (TopCat.toSSet.obj X) _⦋p⦌ → R) (σ : (TopCat.toSSet.obj X) _⦋p + q⦌) :
    swapCup R X p q b a σ = singularCupProduct X b a
      ((TopCat.toSSet.obj X).map (eqToHom (congrArg (fun k => ⦋k⦌) (Nat.add_comm q p))).op
        σ) := by
  simp only [swapCup, singularCupProduct]
  congr 1
  · exact congrArg b (map_eqToHom X (Nat.add_comm q p)
      (SimplexCategory.subinterval 0 q (by omega)) (SimplexCategory.subinterval 0 q (by omega))
      (fun _ => rfl) σ).symm
  · exact congrArg a (map_eqToHom X (Nat.add_comm q p) (SimplexCategory.subinterval q p le_rfl)
      (SimplexCategory.subinterval q p (by omega)) (fun _ => rfl) σ).symm

theorem mk_eq_of_sub (X : TopCat.{u}) (A : Set X) (n : ℕ)
    (z z' : relativeSingularCocycles R R X {A} n)
    (h : (z : (TopCat.toSSet.obj X) _⦋n⦌ → R) - z' ∈ relativeSingularCoboundaries R R X {A} n) :
    (Submodule.Quotient.mk z : relativeSingularCohomology R R X {A} n) =
      Submodule.Quotient.mk z' :=
  (Submodule.Quotient.eq _).2 (by simpa [Submodule.mem_comap] using h)

theorem negOnePow_smul {M : Type*} [AddCommGroup M] [Module R M] (a b : ℕ) (c : M) :
    ((Int.ofNat a * Int.ofNat b).negOnePow : ℤ) • c = (-1 : R) ^ (a * b) • c := by
  have e : Int.ofNat a * Int.ofNat b = ((a * b : ℕ) : ℤ) := by simp
  rw [e, Int.coe_negOnePow_natCast, ← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

theorem castDeg_symm (P : TopPair.{u}) {N N' : ℕ} (e : N = N') {k : ℤ} (h₁ : Int.ofNat N = k)
    (h₂ : Int.ofNat N' = k) (c : relativeSingularCohomology R R P.fst {Set.range P.map} N) :
    castDeg R P h₁ ((pairEquiv R P N).symm c) =
      castDeg R P h₂ ((pairEquiv R P N').symm (relCast R P.fst (Set.range P.map) e c)) := by
  subst e
  rfl

end Reversal

open Reversal in
theorem exists_cup_ne_cup :
    ∃ a b : (TopCat.toSSet.obj (SimplexCategory.toTop.{0}.obj ⦋1⦌)) _⦋1⦌ → ℤ,
      singularCupProduct _ a b ≠ singularCupProduct _ b a ∧
        singularCupProduct _ a b ≠ -singularCupProduct _ b a := by
  classical
  let X := SimplexCategory.toTop.{0}.obj ⦋1⦌
  let τ : (TopCat.toSSet.obj X) _⦋1⦌ := ULift.up (𝟙 _)
  let g : Fin 3 → Fin 2 := ![0, 0, 1]
  let σ : (TopCat.toSSet.obj X) _⦋1 + 1⦌ := act X τ g
  let τ₁ := (TopCat.toSSet.obj X).map (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)).op σ
  let τ₂ := (TopCat.toSSet.obj X).map (SimplexCategory.subinterval (n := 1 + 1) 1 1 (by omega)).op σ
  have hne : τ₁ ≠ τ₂ := by
    intro h
    simp only [τ₁, τ₂, σ, map_act] at h
    have e := congrArg (fun ρ : (TopCat.toSSet.obj X) _⦋1⦌ =>
      (ConcreteCategory.hom (ρ.down : _ ⟶ X)
        (ULift.up (stdSimplex.vertex (S := ℝ) (1 : Fin 2)))).down) h
    simp only [act] at e
    change stdSimplex.map _ (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) =
      stdSimplex.map _ (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) at e
    rw [stdSimplex.map_vertex, stdSimplex.map_vertex] at e
    have := stdSimplex.vertex_injective e
    revert this
    decide
  refine ⟨fun ρ => if ρ = τ₁ then 1 else 0, fun ρ => if ρ = τ₂ then 1 else 0,
    fun h => ?_, fun h => ?_⟩
  · have e := congrFun h σ
    simp only [singularCupProduct] at e
    change (if τ₁ = τ₁ then (1 : ℤ) else 0) * (if τ₂ = τ₂ then 1 else 0) =
      (if τ₁ = τ₂ then 1 else 0) * (if τ₂ = τ₁ then 1 else 0) at e
    simp [hne, Ne.symm hne] at e
  · have e := congrFun h σ
    simp only [singularCupProduct, Pi.neg_apply] at e
    change (if τ₁ = τ₁ then (1 : ℤ) else 0) * (if τ₂ = τ₂ then 1 else 0) =
      -((if τ₁ = τ₂ then 1 else 0) * (if τ₂ = τ₁ then 1 else 0)) at e
    simp [hne, Ne.symm hne] at e

end SingularCup
