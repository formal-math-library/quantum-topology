import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelComplex
import Canon.Soergel.Singular.Hochschild

/-!
# Koszul homology and the complex of the webs of a word

Hochschild homology closes a complex of bimodules: the terms are replaced by the Koszul homology of
the differences of the variables on the left and on the right. Let the terms be sums of modules for
all levels of the letters of a braid word, and let other modules for all levels be their Koszul
homology, compatible with the maps of the letters. Then the homology of the complex of the Koszul
homologies is that of the complex of these modules.

## Main definitions

* `WebsterWilliamson.koszulMap`: the Koszul differential of a family of endomorphisms.
* `WebsterWilliamson.koszulChains`, `WebsterWilliamson.koszulCycles`: homogeneous chains and cycles.
* `WebsterWilliamson.IsKoszulHomology`: the elements of a module are the classes of Koszul cycles.

## Main results

* `WebsterWilliamson.nonempty_levelHomology_equiv_termwiseHomology`: closing a complex.
-/

noncomputable section

namespace WebsterWilliamson

section Homology

variable {R : Type*} [CommRing R] {A₀ A A₁ X : Type*} [AddCommGroup A₀] [Module R A₀]
  [AddCommGroup A] [Module R A] [AddCommGroup A₁] [Module R A₁] [AddCommGroup X] [Module R X]
  {δ₀ : A₀ →ₗ[R] A} {δ : A →ₗ[R] A₁} {d : Module.End R X} {Q₀ Q : Submodule R X}
  {θ₀ : A₀ →ₗ[R] X} {θ : A →ₗ[R] X} {θ₁ : A₁ →ₗ[R] X}

/-- The homology of three modules, in terms of submodules that are isomorphic to them. -/
theorem nonempty_ker_quotient_equiv (h₀ : LinearMap.range θ₀ = Q₀) (h : LinearMap.range θ = Q)
    (hθ : Function.Injective θ) (hθ₁ : Function.Injective θ₁) (hd₀ : ∀ x, d (θ₀ x) = θ (δ₀ x))
    (hd : ∀ x, d (θ x) = θ₁ (δ x)) :
    Nonempty ((LinearMap.ker δ ⧸ (LinearMap.range δ₀).submoduleOf (LinearMap.ker δ)) ≃ₗ[R]
      ((Q ⊓ LinearMap.ker d : Submodule R X) ⧸ (Q₀.map d).submoduleOf (Q ⊓ LinearMap.ker d))) := by
  subst h₀ h
  have hk (x : A) : x ∈ LinearMap.ker δ ↔ θ x ∈ LinearMap.range θ ⊓ LinearMap.ker d := by
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, hd, map_eq_zero_iff θ₁ hθ₁]
    exact ⟨fun h ↦ ⟨⟨x, rfl⟩, h⟩, fun h ↦ h.2⟩
  let e : LinearMap.ker δ ≃ₗ[R] (LinearMap.range θ ⊓ LinearMap.ker d : Submodule R X) :=
    .ofBijective (θ.restrict fun x hx ↦ (hk x).1 hx)
      ⟨fun x y hxy ↦ Subtype.ext (hθ congr(($hxy).1)), fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, rfl⟩ := hy.1
        exact ⟨⟨x, (hk x).2 hy⟩, rfl⟩⟩
  refine ⟨Submodule.Quotient.equiv _ _ e (Submodule.ext fun y ↦ ?_)⟩
  constructor
  · rintro ⟨x, ⟨z, hz⟩, rfl⟩
    exact ⟨θ₀ z, ⟨z, rfl⟩, (hd₀ z).trans (congrArg θ hz)⟩
  · rintro ⟨_, ⟨z, rfl⟩, hz⟩
    refine ⟨e.symm y, ⟨z, hθ ((hd₀ z).symm.trans (hz.trans ?_))⟩, e.apply_symm_apply y⟩
    exact congrArg Subtype.val (e.apply_symm_apply y).symm

end Homology

section Classes

variable {R : Type*} [CommRing R] {V X : Type*} [AddCommGroup V] [Module R V] [AddCommGroup X]
  [Module R X]

/-- The elements `y` that belong to cycles `x` are isomorphic to the cycles modulo the boundaries,
if `C x y` is additive and every `x` has one `y`. -/
theorem exists_classMap {C : Submodule R (V × X)} (hC : ∀ y, (0, y) ∈ C → y = 0)
    {Z B : Submodule R V} {Q : Submodule R X} (h₁ : ∀ x ∈ Z, ∃ y ∈ Q, (x, y) ∈ C)
    (h₂ : ∀ y ∈ Q, ∃ x ∈ Z, (x, y) ∈ C) (h₃ : ∀ x ∈ Z, (x, 0) ∈ C ↔ x ∈ B) :
    ∃ θ : (Z ⧸ B.submoduleOf Z) →ₗ[R] X, Function.Injective θ ∧ LinearMap.range θ = Q ∧
      ∀ x : Z, (x.1, θ (Submodule.Quotient.mk x)) ∈ C := by
  choose f hf hf' using fun x : Z ↦ h₁ x.1 x.2
  have huniq {x : V} {y y' : X} (h : (x, y) ∈ C) (h' : (x, y') ∈ C) : y = y' :=
    sub_eq_zero.1 (hC _ (by simpa using C.sub_mem h h'))
  let F : Z →ₗ[R] X :=
    { toFun := f
      map_add' x x' := huniq (hf' _) (C.add_mem (hf' x) (hf' x'))
      map_smul' r x := huniq (hf' _) (C.smul_mem r (hf' x)) }
  have hF (x : Z) : F x = 0 ↔ x ∈ B.submoduleOf Z := by
    refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ huniq (hf' x) h⟩ (h₃ x.1 x.2)
    exact h ▸ hf' x
  let θ := (B.submoduleOf Z).liftQ F fun x hx ↦ (hF x).2 hx
  refine ⟨θ, (injective_iff_map_eq_zero θ).2 fun x hx ↦ ?_, ?_, hf'⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 ((hF x).1 hx)
  · refine le_antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact hf x
    · obtain ⟨x, hx, hxy⟩ := h₂ y hy
      exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, huniq (hf' ⟨x, hx⟩) hxy⟩

end Classes

section Koszul

open Soergel

variable {k : Type} [CommRing k] {N : ℕ} {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
  (M : GradedBimoduleComplex k wl wr) (el : Fin N → ι) (er : Fin N → κ) {X : Type*}
  [AddCommGroup X] [Module k X] {d : Module.End k X}
  {C : Submodule k ((Finset (Fin N) → M.carrier) × X)} {Q : ℤ → Submodule k X} {l p : ℤ}

/-- **The homology of the complex of the Koszul homologies** is that of a complex whose elements
are the classes of the Koszul cycles. -/
theorem nonempty_termwiseHomology_equiv_of_classes (hC : ∀ y, (0, y) ∈ C → y = 0)
    (h₁ : ∀ b, ∀ x ∈ M.hochschildCycles el er l p b, ∃ y ∈ Q b, (x, y) ∈ C)
    (h₂ : ∀ b, ∀ y ∈ Q b, ∃ x ∈ M.hochschildCycles el er l p b, (x, y) ∈ C)
    (h₃ : ∀ b, ∀ x ∈ M.hochschildCycles el er l p b,
      (x, 0) ∈ C ↔ x ∈ M.hochschildBoundaries el er l p b)
    (hd : ∀ b, ∀ x ∈ M.hochschildCycles el er l p b, ∀ y, (x, y) ∈ C →
      (M.d.compLeft (Finset (Fin N)) x, d y) ∈ C) (b : ℤ) :
    Nonempty (M.termwiseHomology el er l p b ≃ₗ[k]
      ((Q b ⊓ LinearMap.ker d : Submodule k X) ⧸
        ((Q (b - 1)).map d).submoduleOf (Q b ⊓ LinearMap.ker d))) := by
  choose θ hθ hθ' hθC using fun b ↦ exists_classMap hC (h₁ b) (h₂ b) (h₃ b)
  have huniq {x : Finset (Fin N) → M.carrier} {y y' : X} (h : (x, y) ∈ C) (h' : (x, y') ∈ C) :
      y = y' := sub_eq_zero.1 (hC _ (by simpa using C.sub_mem h h'))
  have h (b b' : ℤ) (hb : b + 1 = b') (x : M.termHomology el er l p b) :
      d (θ b x) = θ b' (M.termHomologyMap el er l p b b' hb x) := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact huniq (hd b _ x.2 _ (hθC b x))
      (hθC b' ⟨_, M.compLeft_d_mem_hochschildCycles el er hb x.1 x.2⟩)
  exact nonempty_ker_quotient_equiv (hθ' (b - 1)) (hθ' b) (hθ b) (hθ (b + 1)) (h _ _ _) (h _ _ _)

end Koszul

section Graded

variable {R : Type*} [CommRing R] {N : ℕ} {Y X : Type*} [AddCommGroup Y] [Module R Y]
  [AddCommGroup X] [Module R X]

/-- The Koszul differential of a family of endomorphisms. -/
def koszulMap (θ : Fin N → Module.End R Y) : Module.End R (Finset (Fin N) → Y) :=
  LinearMap.pi fun B ↦ ∑ i ∈ Bᶜ, ((-1 : ℤ) ^ ((insert i B).filter (· < i)).card) •
    θ i ∘ₗ LinearMap.proj (insert i B)

theorem koszulMap_apply (θ : Fin N → Module.End R Y) (x : Finset (Fin N) → Y)
    (B : Finset (Fin N)) : koszulMap θ x B =
      ∑ i ∈ Bᶜ, ((-1 : ℤ) ^ ((insert i B).filter (· < i)).card) • θ i (x (insert i B)) := by
  simp [koszulMap]

/-- The Koszul chains of degree `l`, for operators of degree two. -/
def koszulChains (P : ℤ → Submodule R Y) (l p : ℤ) : Submodule R (Finset (Fin N) → Y) :=
  Submodule.pi Set.univ fun B ↦ if (B.card : ℤ) = l then P (p - 2 * l) else ⊥

theorem mem_koszulChains {P : ℤ → Submodule R Y} {l p : ℤ} {x : Finset (Fin N) → Y} :
    x ∈ koszulChains P l p ↔ ∀ B : Finset (Fin N),
      ((B.card : ℤ) = l → x B ∈ P (p - 2 * l)) ∧ ((B.card : ℤ) ≠ l → x B = 0) := by
  simp only [koszulChains, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  refine forall_congr' fun B ↦ ?_
  by_cases h : (B.card : ℤ) = l <;> simp [h]

/-- The Koszul cycles. -/
def koszulCycles (θ : Fin N → Module.End R Y) (P : ℤ → Submodule R Y) (l p : ℤ) :
    Submodule R (Finset (Fin N) → Y) :=
  koszulChains P l p ⊓ LinearMap.ker (koszulMap θ)

/-- The elements of `X` are the classes of the Koszul cycles of degree `l` of some operators on
`Y`. -/
structure IsKoszulHomology (θ : Fin N → Module.End R Y) (P : ℤ → Submodule R Y)
    (Q : ℤ → Submodule R X) (l : ℤ) (C : Submodule R ((Finset (Fin N) → Y) × X)) : Prop where
  eq_zero (y : X) (h : (0, y) ∈ C) : y = 0
  exists_class (p : ℤ) (x : Finset (Fin N) → Y) (hx : x ∈ koszulCycles θ P l p) :
    ∃ y ∈ Q p, (x, y) ∈ C
  exists_cycle (p : ℤ) (y : X) (hy : y ∈ Q p) : ∃ x ∈ koszulCycles θ P l p, (x, y) ∈ C
  zero_mem_iff (p : ℤ) (x : Finset (Fin N) → Y) (hx : x ∈ koszulCycles θ P l p) :
    (x, 0) ∈ C ↔ x ∈ (koszulChains P (l + 1) p).map (koszulMap θ)

end Graded

section Levels

open Soergel

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [CommRing k] {N : ℕ}
  {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ} {M : GradedBimoduleComplex k wl wr} {el : Fin N → ι}
  {er : Fin N → κ} {Y X : Levels μ w → Type*} [∀ I, AddCommGroup (Y I)] [∀ I, Module k (Y I)]
  [∀ I, AddCommGroup (X I)] [∀ I, Module k (X I)] (hwl : ∀ s, wl (el s) = 2)
  {f : Fin w.length → ∀ I J, Y I →ₗ[k] Y J} {P : ∀ I, ℤ → Submodule k (Y I)}
  {f' : Fin w.length → ∀ I J, X I →ₗ[k] X J} {Q : ∀ I, ℤ → Submodule k (X I)}
  {θ : ∀ I, Fin N → Module.End k (Y I)} {l : ℤ}
  {C : ∀ I, Submodule k ((Finset (Fin N) → Y I) × X I)} (e : M.carrier ≃ₗ[k] ∀ I, Y I)

/-- The part of a family of elements of the complex for given levels. -/
def levelPart (I : Levels μ w) : (Finset (Fin N) → M.carrier) →ₗ[k] (Finset (Fin N) → Y I) :=
  (LinearMap.proj I ∘ₗ e.toLinearMap).compLeft _

theorem levelPart_surjective (x : ∀ I, Finset (Fin N) → Y I) :
    ∃ z : Finset (Fin N) → M.carrier, ∀ I, levelPart e I z = x I :=
  ⟨fun B ↦ e.symm fun I ↦ x I B, fun I ↦ funext fun B ↦
    congrFun (e.apply_symm_apply fun I ↦ x I B) I⟩

theorem levelPart_injective {z z' : Finset (Fin N) → M.carrier}
    (h : ∀ I, levelPart e I z = levelPart e I z') : z = z' :=
  funext fun B ↦ e.injective (funext fun I ↦ congrFun (h I) B)

include hwl in
/-- The Koszul chains of the complex are those of the modules for all levels. -/
theorem mem_hochschildChains_iff (hP : ∀ p b m, m ∈ M.piece p b ↔ e m ∈ levelPiece P p b)
    {p b : ℤ} {x : Finset (Fin N) → M.carrier} : x ∈ M.hochschildChains el l p b ↔
      ∀ I : Levels μ w, levelPart e I x ∈
        if I.degree = b then koszulChains (P I) l (p - I.shift) else ⊥ := by
  have h (B : Finset (Fin N)) (hB : (B.card : ℤ) = l) (I : Levels μ w) :
      p - ∑ t ∈ B, wl (el t) - I.shift = p - I.shift - 2 * l := by
    rw [Finset.sum_congr rfl fun t _ ↦ hwl t, Finset.sum_const, nsmul_eq_mul, ← hB]
    ring
  have h₁ (m : M.carrier) : m = 0 ↔ ∀ I, e m I = 0 := by
    rw [← e.map_eq_zero_iff, funext_iff]
    rfl
  rw [M.mem_hochschildChains]
  constructor
  · intro hx I
    split_ifs with hI
    · refine mem_koszulChains.2 fun B ↦ ⟨fun hB ↦ ?_, fun hB ↦ (h₁ _).1 ((hx B).2 hB) I⟩
      have h' := (hP _ _ _).1 ((hx B).1 hB) I (Set.mem_univ I)
      simp only [if_pos hI, h B hB I] at h'
      exact h'
    · refine funext fun B ↦ ?_
      by_cases hB : (B.card : ℤ) = l
      · have h' := (hP _ _ _).1 ((hx B).1 hB) I (Set.mem_univ I)
        simp only [if_neg hI] at h'
        exact h'
      · exact (h₁ _).1 ((hx B).2 hB) I
  · refine fun hx B ↦ ⟨fun hB ↦ (hP _ _ _).2 fun I _ ↦ ?_, fun hB ↦ (h₁ _).2 fun I ↦ ?_⟩
    · have hx := hx I
      dsimp only
      split_ifs at hx ⊢ with hI
      · exact h B hB I ▸ (mem_koszulChains.1 hx B).1 hB
      · exact congrFun hx B
    · have hx := hx I
      split_ifs at hx with hI
      exacts [(mem_koszulChains.1 hx B).2 hB, congrFun hx B]

/-- The Koszul differential of the complex is that of the modules for all levels. -/
theorem levelPart_hochschildDiff
    (hθ : ∀ s m I, e ((M.xl (el s) - M.xr (er s)) m) I = θ I s (e m I))
    (x : Finset (Fin N) → M.carrier) (I : Levels μ w) :
    levelPart e I (M.hochschildDiff el er x) = koszulMap (θ I) (levelPart e I x) := by
  funext B
  rw [koszulMap_apply]
  change e (∑ i ∈ Bᶜ, _) I = _
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, Pi.smul_apply, hθ]
  rfl

include hwl in
/-- **Closing a complex**: let the terms of a complex of bimodules be modules for all levels of the
letters of a word, and let other modules be their Koszul homology. Then the homology of the complex
of these modules is that of the complex of the Koszul homologies. -/
theorem nonempty_levelHomology_equiv_termwiseHomology (hd : ∀ m, e (M.d m) = levelDiff f (e m))
    (hP : ∀ p b m, m ∈ M.piece p b ↔ e m ∈ levelPiece P p b)
    (hθ : ∀ s m I, e ((M.xl (el s) - M.xr (er s)) m) I = θ I s (e m I))
    (hC : ∀ I, IsKoszulHomology (θ I) (P I) (Q I) l (C I))
    (hf : ∀ t I J p, ∀ x ∈ koszulCycles (θ I) (P I) l p, ∀ y, (x, y) ∈ C I →
      ((f t I J).compLeft _ x, f' t I J y) ∈ C J) (p b : ℤ) :
    Nonempty (M.termwiseHomology el er l p b ≃ₗ[k] levelHomology f' Q p b) := by
  have hc {b : ℤ} {x : Finset (Fin N) → M.carrier} (hx : x ∈ M.hochschildCycles el er l p b)
      {I : Levels μ w} (hI : I.degree = b) :
      levelPart e I x ∈ koszulCycles (θ I) (P I) l (p - I.shift) := by
    have h := (mem_hochschildChains_iff hwl e hP).1 hx.1 I
    rw [if_pos hI] at h
    refine ⟨h, LinearMap.mem_ker.2 ?_⟩
    rw [← levelPart_hochschildDiff e hθ, LinearMap.mem_ker.1 hx.2, map_zero]
  have hc' {b : ℤ} {x : Finset (Fin N) → M.carrier} (hx : x ∈ M.hochschildCycles el er l p b)
      {I : Levels μ w} (hI : I.degree ≠ b) : levelPart e I x = 0 := by
    have h := (mem_hochschildChains_iff hwl e hP).1 hx.1 I
    rwa [if_neg hI] at h
  let D : Submodule k ((Finset (Fin N) → M.carrier) × ∀ I, X I) :=
    ⨅ I, (C I).comap ((levelPart e I).prodMap (LinearMap.proj I))
  have hD {x : Finset (Fin N) → M.carrier} {y : ∀ I, X I} :
      (x, y) ∈ D ↔ ∀ I, (levelPart e I x, y I) ∈ C I := by
    simp [D]
  refine nonempty_termwiseHomology_equiv_of_classes M el er (C := D) (Q := levelPiece Q p)
    (fun y hy ↦ funext fun I ↦ (hC I).eq_zero _ ?_) (fun b x hx ↦ ?_) (fun b y hy ↦ ?_)
      (fun b x hx ↦ ?_) (fun b x hx y hxy ↦ ?_) b
  · simpa using hD.1 hy I
  · have h (I : Levels μ w) : ∃ y ∈ if I.degree = b then Q I (p - I.shift) else ⊥,
        (levelPart e I x, y) ∈ C I := by
      split_ifs with hI
      · exact (hC I).exists_class _ _ (hc hx hI)
      · exact ⟨0, zero_mem _, (hc' hx hI).symm ▸ zero_mem (C I)⟩
    choose y hy hxy using h
    exact ⟨y, fun I _ ↦ hy I, hD.2 hxy⟩
  · have h (I : Levels μ w) : ∃ x ∈ if I.degree = b then koszulCycles (θ I) (P I) l (p - I.shift)
        else ⊥, (x, y I) ∈ C I := by
      have h : y I ∈ if I.degree = b then Q I (p - I.shift) else ⊥ := hy I (Set.mem_univ I)
      split_ifs at h ⊢ with hI
      · exact (hC I).exists_cycle _ _ h
      · exact ⟨0, zero_mem _, ((Submodule.mem_bot k).1 h).symm ▸ zero_mem (C I)⟩
    choose x hx hxy using h
    obtain ⟨z, hz⟩ := levelPart_surjective e x
    refine ⟨z, ⟨(mem_hochschildChains_iff hwl e hP).2 fun I ↦ ?_, ?_⟩, hD.2 fun I ↦ hz I ▸ hxy I⟩
    · have h := hx I
      rw [hz]
      split_ifs at h ⊢ with hI
      exacts [h.1, h]
    · refine LinearMap.mem_ker.2 (levelPart_injective e fun I ↦ ?_)
      rw [levelPart_hochschildDiff e hθ, hz, map_zero]
      have h := hx I
      split_ifs at h with hI
      exacts [h.2, (congrArg _ h).trans (map_zero _)]
  · rw [hD]
    constructor
    · intro h
      have h (I : Levels μ w) : ∃ z ∈ if I.degree = b then koszulChains (P I) (l + 1) (p - I.shift)
          else ⊥, koszulMap (θ I) z = levelPart e I x := by
        split_ifs with hI
        · exact ((hC I).zero_mem_iff _ _ (hc hx hI)).1 (h I)
        · exact ⟨0, zero_mem _, (map_zero _).trans (hc' hx hI).symm⟩
      choose z hz hzx using h
      obtain ⟨v, hv⟩ := levelPart_surjective e z
      exact ⟨v, (mem_hochschildChains_iff hwl e hP).2 fun I ↦ hv I ▸ hz I,
        levelPart_injective e fun I ↦ by rw [levelPart_hochschildDiff e hθ, hv, hzx]⟩
    · rintro ⟨z, hz, rfl⟩ I
      by_cases hI : I.degree = b
      · refine ((hC I).zero_mem_iff _ _ (hc hx hI)).2 ⟨levelPart e I z, ?_, ?_⟩
        · have h := (mem_hochschildChains_iff hwl e hP).1 hz I
          rwa [if_pos hI] at h
        · exact (levelPart_hochschildDiff e hθ z I).symm
      · exact (hc' hx hI).symm ▸ zero_mem (C I)
  · rw [hD] at hxy ⊢
    intro J
    let c (t : Fin w.length) (I : Levels μ w) : k := (-1) ^ (∑ s ∈ Finset.Iio t, (I s : ℕ))
    have hf (t : Fin w.length) (I : Levels μ w) :
        ((f t I J).compLeft _ (levelPart e I x), f' t I J (y I)) ∈ C J := by
      by_cases hI : I.degree = b
      · exact hf t I J _ _ (hc hx hI) _ (hxy I)
      · have hx := hc' hx hI
        have h := hxy I
        rw [hx] at h ⊢
        rw [(hC I).eq_zero _ h, map_zero, map_zero]
        exact zero_mem (C J)
    have h := (C J).sum_mem fun I (_ : I ∈ Finset.univ) ↦ (C J).sum_mem
      fun t (_ : t ∈ Finset.univ) ↦ (C J).smul_mem (c t I) (hf t I)
    convert h using 1
    refine Prod.ext (funext fun B ↦ ?_) ?_
    · simp only [Prod.fst_sum, Finset.sum_apply]
      refine (congrFun (hd (x B)) J).trans ?_
      simp [levelDiff, c, levelPart]
    · simp only [Prod.snd_sum]
      simp [levelDiff, c]

end Levels

end WebsterWilliamson
