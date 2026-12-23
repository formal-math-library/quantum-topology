import Canon.Lemmas.StatementNotions.GenusOne.BaseChange
import Canon.Lemmas.StatementNotions.GenusOne.TwistedLattice
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.FiniteType

/-!
# Semilinear automorphisms of homomorphisms into a twisted lattice

Let `Y` be the maps over a commutative ring `H` from a lattice `Q` to `I ^ n` times a lattice `N`.
Over a flat extension of the base ring, semilinear automorphisms of `Q` and `N` give one of `Y`: by
flatness the extension of `Y` consists of the maps over the extension of `H` between the extensions.

## Main result

* `StatementNotions.GenusOne.exists_semilinear_hom`
-/

open TensorProduct MulOpposite

namespace StatementNotions.GenusOne

section Evaluation

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {Q N Y : Type*}
  [AddCommGroup Q] [Module R Q] [Module.FinitePresentation R Q] [AddCommGroup N] [Module R N]
  [AddCommGroup Y] [Module R Y]

variable (S) in
/-- The extension of an evaluation. -/
private noncomputable def extendEv (ev : Y →ₗ[R] Q →ₗ[R] N) :
    Extend R S Y →ₗ[S] Extend R S Q →ₗ[S] Extend R S N :=
  (Module.FinitePresentation.isBaseChange_map R Q N S).equiv.toLinearMap ∘ₗ ev.baseChange S

private theorem extendEv_tmul (ev : Y →ₗ[R] Q →ₗ[R] N) (s t : S) (y : Y) (q : Q) :
    extendEv S ev (Extend.tmul R S s y) (Extend.tmul R S t q) =
      Extend.tmul R S (s * t) (ev y q) := by
  have h : extendEv S ev (Extend.tmul R S s y) = s • (ev y).baseChange S :=
    (Module.FinitePresentation.isBaseChange_map R Q N S).equiv_tmul s (ev y)
  rw [h]
  rfl

private theorem extendEv_injective {ev : Y →ₗ[R] Q →ₗ[R] N} (hev : Function.Injective ev) :
    Function.Injective (extendEv S ev) :=
  (Module.FinitePresentation.isBaseChange_map R Q N S).equiv.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := S) ev hev)

variable {H : Type*} [CommRing H] [Algebra R H] [Module H Q] [IsScalarTower R H Q] [Module H N]
  [IsScalarTower R H N]

private theorem eq_zero_of_forall_proj {R S T X : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup X] [Module R X] [Finite T] {z : S ⊗[R] (T → X)}
    (hz : ∀ c, (LinearMap.proj (R := R) (φ := fun _ : T => X) c).lTensor S z = 0) : z = 0 := by
  classical
  have := Fintype.ofFinite T
  have h (z : S ⊗[R] (T → X)) (c : T) : TensorProduct.piRight R R S (fun _ : T => X) z c =
      (LinearMap.proj (R := R) (φ := fun _ : T => X) c).lTensor S z := by
    induction z with
    | zero => simp
    | add v w hv hw => rw [map_add, map_add, Pi.add_apply, hv, hw]
    | tmul s x => simp
  exact (TensorProduct.piRight R R S (fun _ : T => X)).map_eq_zero_iff.1
    (funext fun c => (h z c).trans (hz c))

/-- The maps over `H` with values in a submodule come from the extension of those over `R`. -/
private theorem exists_extendEv_eq [Algebra.FiniteType R H] {ev : Y →ₗ[R] Q →ₗ[R] N}
    {N₁ : Submodule H N} (hY : ∀ f : Q →ₗ[R] N, f ∈ LinearMap.range ev ↔
      (∀ (c : H) q, f (c • q) = c • f q) ∧ ∀ q, f q ∈ N₁)
    (g : Extend R S Q →ₗ[S ⊗[R] H] Extend R S N)
    (hg : ∀ q, g q ∈ LinearMap.range (Extend.map R S N₁.subtype)) :
    ∃ y, ∀ q, extendEv S ev y q = g q := by
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := R) (A := H)
  have hmem (y : Y) := (hY (ev y)).1 ⟨y, rfl⟩
  -- the evaluation with values in the submodule
  let ev₁ : Y →ₗ[R] Q →ₗ[R] N₁ :=
    LinearMap.mk₂ R (fun y q => ⟨ev y q, (hmem y).2 q⟩)
      (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))
      (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))
  -- the maps that commute with the generators of `H`
  let T (c : t) : (Q →ₗ[R] N₁) →ₗ[R] Q →ₗ[R] N₁ :=
    LinearMap.lcomp R N₁ (Algebra.lsmul R R Q (c : H)) -
      LinearMap.llcomp R Q N₁ N₁ (Algebra.lsmul R R N₁ (c : H))
  have hT : Function.Exact ev₁ (LinearMap.pi T) := fun f => by
    refine ⟨fun hf => ?_, ?_⟩
    · have hc (c : H) (q : Q) : f (c • q) = c • f q := by
        have h : c ∈ Algebra.adjoin R (t : Set H) := ht ▸ Algebra.mem_top
        induction h using Algebra.adjoin_induction generalizing q with
        | mem c hc =>
          exact sub_eq_zero.1 (LinearMap.congr_fun (congrFun hf ⟨c, hc⟩) q)
        | algebraMap r => rw [algebraMap_smul, algebraMap_smul, map_smul]
        | add c d _ _ hc hd => rw [add_smul, map_add, hc, hd, add_smul]
        | mul c d _ _ hc hd => rw [mul_smul, hc, hd, mul_smul]
      obtain ⟨y, hy⟩ := (hY (N₁.subtype.restrictScalars R ∘ₗ f)).2
        ⟨fun c q => congrArg Subtype.val (hc c q), fun q => (f q).2⟩
      exact ⟨y, LinearMap.ext fun q => Subtype.ext (LinearMap.congr_fun hy q)⟩
    · rintro ⟨y, rfl⟩
      exact funext fun c => LinearMap.ext fun q =>
        sub_eq_zero.2 (Subtype.ext ((hmem y).1 c q))
  -- the given map has values in the extension of the submodule
  have hi := Extend.map_injective (R := R) (S := S) (f := N₁.subtype) N₁.injective_subtype
  let g₁ : Extend R S Q →ₗ[S ⊗[R] H] Extend R S N₁ :=
    (LinearEquiv.ofInjective _ hi).symm.toLinearMap ∘ₗ g.codRestrict _ hg
  have hg₁ (q) : Extend.map R S N₁.subtype (g₁ q) = g q :=
    congrArg Subtype.val ((LinearEquiv.ofInjective _ hi).apply_symm_apply _)
  let β : S ⊗[R] (Q →ₗ[R] N₁) ≃ₗ[S] Extend R S Q →ₗ[S] Extend R S N₁ :=
    (Module.FinitePresentation.isBaseChange_map R Q N₁ S).equiv
  have hβ (s u : S) (f : Q →ₗ[R] N₁) (q : Q) :
      β (s ⊗ₜ f) (Extend.tmul R S u q) = Extend.tmul R S (s * u) (f q) :=
    LinearMap.congr_fun ((Module.FinitePresentation.isBaseChange_map R Q N₁ S).equiv_tmul s f) _
  have hT' (c : t) (w : S ⊗[R] (Q →ₗ[R] N₁)) (x : Extend R S Q) : β ((T c).lTensor S w) x =
      β w ((1 ⊗ₜ (c : H) : S ⊗[R] H) • x) - (1 ⊗ₜ (c : H) : S ⊗[R] H) • β w x := by
    induction w with
    | zero => simp
    | add v w hv hw =>
      rw [map_add, map_add, LinearMap.add_apply, hv, hw, map_add, LinearMap.add_apply,
        LinearMap.add_apply, smul_add]
      abel
    | tmul s f =>
      induction x using Extend.induction_on with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, hx, hy, smul_add, map_add, map_add, smul_add]
        abel
      | tmul u q =>
        rw [LinearMap.lTensor_tmul, hβ, hβ, Extend.tmul_smul_tmul, Extend.tmul_smul_tmul, hβ,
          one_mul, one_mul, ← Extend.tmul_sub]
        rfl
  have hz : (LinearMap.pi T).lTensor S (β.symm (g₁.restrictScalars S)) = 0 :=
    eq_zero_of_forall_proj fun c => by
      rw [← LinearMap.lTensor_comp_apply, LinearMap.proj_pi]
      refine β.map_eq_zero_iff.1 (LinearMap.ext fun x => ?_)
      rw [hT', β.apply_symm_apply]
      exact sub_eq_zero.2 (g₁.map_smul _ _)
  obtain ⟨y, hy⟩ := (Module.Flat.lTensor_exact S hT _).1 hz
  have h (y : Extend R S Y) (q : Extend R S Q) :
      extendEv S ev y q = Extend.map R S N₁.subtype (extendEv S ev₁ y q) := by
    induction y using Extend.induction_on with
    | zero => simp
    | add y y' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul s y =>
      induction q using Extend.induction_on with
      | zero => simp
      | add q q' h h' => simp only [map_add, h, h']
      | tmul t q => rw [extendEv_tmul, extendEv_tmul]; rfl
  have hy' : extendEv S ev₁ y = g₁.restrictScalars S := (congrArg β hy).trans (β.apply_symm_apply _)
  exact ⟨y, fun q => (h y q).trans ((congrArg _ (LinearMap.congr_fun hy' q)).trans (hg₁ q))⟩

end Evaluation

section Power

variable {ι C : Type*} [CommRing C] {M : Type*} [AddCommGroup M] [Module C M] {g g' : ι → C} {n : ℕ}

omit [AddCommGroup M] [Module C M] in
private theorem prod_mem_span_pow (g : ι → C) (f : Fin n → ι) :
    ∏ l, g (f l) ∈ Ideal.span (Set.range g) ^ n := by
  simpa using Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ => Ideal.span (Set.range g))
    fun l _ => Ideal.subset_span (Set.mem_range_self (f l))

/-- The products of `n` generators of an ideal `I` with vectors span `I ^ n M` additively. -/
private theorem smul_pow_induction {p : M → Prop} (h₀ : p 0) (ha : ∀ x y, p x → p y → p (x + y))
    (hg : ∀ (f : Fin n → ι) m, p ((∏ l, g (f l)) • m)) {z : M}
    (hz : z ∈ Ideal.span (Set.range g) ^ n • (⊤ : Submodule C M)) : p z := by
  induction n generalizing p z with
  | zero => simpa using hg Fin.elim0 z
  | succ n ih =>
    rw [pow_succ', Submodule.mul_smul] at hz
    refine Submodule.smul_induction_on hz (fun r hr x hx => ?_) ha
    refine ih (p := fun x => p (r • x)) (by simpa using h₀)
      (fun x y hx hy => by simpa only [smul_add] using ha _ _ hx hy) (fun f m => ?_) hx
    induction hr using Submodule.span_induction generalizing m with
    | mem r hr =>
      obtain ⟨i, rfl⟩ := hr
      simpa [Fin.prod_univ_succ, mul_smul] using hg (Fin.cons i f) m
    | zero => simpa using h₀
    | add r s _ _ hr hs => simpa only [add_smul] using ha _ _ (hr m) (hs m)
    | smul c r _ hr => simpa only [smul_eq_mul, smul_comm c, mul_smul] using hr (c • m)

/-- A semilinear automorphism of `I ^ n M` given by one of `M` has its symmetries. -/
private theorem exists_smul_of_pow {D : Type*} [Ring D] [Module D M] [SMulCommClass D C M]
    {τ : M ≃+ M} {τ' : ↥(Ideal.span (Set.range g) ^ n • (⊤ : Submodule C M)) ≃+
      ↥(Ideal.span (Set.range g) ^ n • (⊤ : Submodule C M))}
    (hτ' : ∀ (f : Fin n → ι) (m : M) (z : ↥(Ideal.span (Set.range g) ^ n • (⊤ : Submodule C M))),
      (z : M) = (∏ l, g (f l)) • m → (τ' z : M) = (∏ l, g' (f l)) • τ m) {d d' : D}
    (hd : ∀ m, τ (d • m) = d' • τ m)
    (z z' : ↥(Ideal.span (Set.range g) ^ n • (⊤ : Submodule C M))) (hz : (z' : M) = d • (z : M)) :
    (τ' z' : M) = d' • (τ' z : M) := by
  obtain ⟨x, x', hx, hx', h⟩ : ∃ x x' : ↥(Ideal.span (Set.range g) ^ n • (⊤ : Submodule C M)),
      (x : M) = z ∧ (x' : M) = d • (z : M) ∧ (τ' x' : M) = d' • (τ' x : M) := by
    refine smul_pow_induction (p := fun z => ∃ x x' : ↥(Ideal.span (Set.range g) ^ n •
      (⊤ : Submodule C M)), (x : M) = z ∧ (x' : M) = d • z ∧ (τ' x' : M) = d' • (τ' x : M))
      ⟨0, 0, by simp⟩ ?_ (fun f m => ?_) z.2
    · rintro - - ⟨x, x', rfl, hx, h⟩ ⟨y, y', rfl, hy, h'⟩
      exact ⟨x + y, x' + y', by simp [smul_add, hx, hy, h, h']⟩
    · have hm (m : M) : (∏ l, g (f l)) • m ∈ Ideal.span (Set.range g) ^ n • (⊤ : Submodule C M) :=
        Submodule.smul_mem_smul (prod_mem_span_pow g f) Submodule.mem_top
      refine ⟨⟨_, hm m⟩, ⟨_, hm (d • m)⟩, rfl, (smul_comm d _ m).symm, ?_⟩
      rw [hτ' f (d • m) _ rfl, hτ' f m _ rfl, hd, smul_comm d']
  rwa [Subtype.ext (hz.trans hx'.symm), ← Subtype.ext hx]

end Power

section Hom

variable {R S A B H : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] [Ring A]
  [Algebra R A] [Ring B] [Algebra R B] [CommRing H] [Algebra R H] [Algebra.FiniteType R H]
  {Q N Y : Type*} [AddCommGroup Q] [Module R Q] [Module.FinitePresentation R Q] [Module A Q]
  [IsScalarTower R A Q] [Module H Q] [IsScalarTower R H Q] [AddCommGroup N] [Module R N]
  [Module B N] [IsScalarTower R B N] [Module H N] [IsScalarTower R H N] [SMulCommClass B H N]
  [AddCommGroup Y] [Module R Y] [Module B Y] [IsScalarTower R B Y] [Module Aᵐᵒᵖ Y]
  [IsScalarTower R Aᵐᵒᵖ Y] {ι : Type*}

omit [Module.Flat R S] [Algebra.FiniteType R H] in
private theorem smul_comm_extend (b : S ⊗[R] B) (c : S ⊗[R] H) (x : Extend R S N) :
    b • c • x = c • b • x := by
  induction b with
  | zero => simp
  | add b b' h h' => simp only [add_smul, smul_add, h, h']
  | tmul s b =>
    induction c with
    | zero => simp
    | add c c' h h' => simp only [add_smul, smul_add, h, h']
    | tmul t c =>
      induction x using Extend.induction_on with
      | zero => simp
      | add x y h h' => simp only [smul_add, h, h']
      | tmul u n => simp only [Extend.tmul_smul_tmul, mul_left_comm s, smul_comm b]

omit [Module.Flat R S] [Algebra.FiniteType R H] in
/-- The extension of a multiple of a lattice. -/
private theorem range_map_subtype (h : ι → H) (n : ℕ) :
    LinearMap.range (Extend.map R S (Ideal.span (Set.range h) ^ n • (⊤ : Submodule H N)).subtype) =
      Ideal.span (Set.range fun i => (1 : S) ⊗ₜ[R] h i) ^ n • ⊤ := by
  have hp (f : Fin n → ι) : (1 : S) ⊗ₜ[R] (∏ l, h (f l)) = ∏ l, (1 : S) ⊗ₜ[R] h (f l) :=
    map_prod (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H) _ _
  refine le_antisymm ?_ fun z hz => smul_pow_induction (zero_mem _) (fun _ _ => add_mem)
    (fun f m => ?_) hz
  · rintro - ⟨x, rfl⟩
    induction x using Extend.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul s x =>
      refine smul_pow_induction (p := fun x => Extend.tmul R S s x ∈ _) (by simp [Extend.tmul_zero])
        (fun x y hx hy => by rw [Extend.tmul_add]; exact add_mem hx hy) (fun f m => ?_) x.2
      rw [← one_mul s, ← Extend.tmul_smul_tmul, hp]
      exact Submodule.smul_mem_smul (prod_mem_span_pow _ f) Submodule.mem_top
  · rw [← hp]
    induction m using Extend.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add]; exact add_mem hx hy
    | tmul s m =>
      rw [Extend.tmul_smul_tmul]
      exact ⟨Extend.tmul R S _
        ⟨_, Submodule.smul_mem_smul (prod_mem_span_pow h f) Submodule.mem_top⟩, rfl⟩

/-- **Homomorphisms into a twisted lattice**: semilinear automorphisms of two lattices over a flat
extension give one of the homomorphisms from the first to `I ^ n` times the second. -/
theorem exists_semilinear_hom {ev : Y →ₗ[R] Q →ₗ[R] N} (hev : Function.Injective ev)
    (hevB : ∀ (b : B) y q, ev (b • y) q = b • ev y q)
    (hevA : ∀ (a : A) y q, ev (op a • y) q = ev y (a • q)) {h : ι → H} {n : ℕ}
    (hY : ∀ f : Q →ₗ[R] N, f ∈ LinearMap.range ev ↔ (∀ (c : H) q, f (c • q) = c • f q) ∧
      ∀ q, f q ∈ Ideal.span (Set.range h) ^ n • (⊤ : Submodule H N))
    {κ : S ⊗[R] H ≃+* S ⊗[R] H} {θ : S ⊗[R] A ≃+* S ⊗[R] A} {η : S ⊗[R] B ≃+* S ⊗[R] B}
    {σ : Extend R S Q ≃+ Extend R S Q} (hσA : ∀ (a : S ⊗[R] A) q, σ (a • q) = θ a • σ q)
    (hσH : ∀ (c : S ⊗[R] H) q, σ (c • q) = κ c • σ q) {τ : Extend R S N ≃+ Extend R S N}
    (hτB : ∀ (b : S ⊗[R] B) m, τ (b • m) = η b • τ m)
    (hτH : ∀ (c : S ⊗[R] H) m, τ (c • m) = κ c • τ m) {h' : ι → S ⊗[R] H}
    (hs : Ideal.span (Set.range h') = Ideal.span (Set.range fun i => (1 : S) ⊗ₜ[R] h i))
    (hh : ∀ i j, κ (1 ⊗ₜ h i) * h' j = κ (1 ⊗ₜ h j) * h' i)
    (h₀ : ∀ m : Extend R S N, (∀ i, ((1 : S) ⊗ₜ[R] h i) • m = 0) → m = 0)
    (h₁ : ∀ m : Extend R S N, (∀ i, κ (1 ⊗ₜ h i) • m = 0) → m = 0) {r : ℕ}
    {w : Fin r → Y →ₗ[B] Y} {e : Fin r → H} (hw : ∀ j y q, ev (w j y) q = ev y (e j • q))
    {W : Fin r → Fin r → S} (hW : ∀ j, κ (1 ⊗ₜ e j) = ∑ k, W j k ⊗ₜ e k) :
    ∃ φ : Extend R S Y ≃+ Extend R S Y, (∀ (b : S ⊗[R] B) y, φ (b • y) = η b • φ y) ∧
      (∀ (a : S ⊗[R] A) y, φ (op a • y) = op (θ a) • φ y) ∧
      ∀ j y, φ (Extend.map R S (w j) y) = ∑ k, W j k • Extend.map R S (w k) (φ y) := by
  have hP := exists_semilinear_pow_smul hτH hs hh h₀ h₁ n
  set P := Ideal.span (Set.range fun i => (1 : S) ⊗ₜ[R] h i) ^ n •
    (⊤ : Submodule (S ⊗[R] H) (Extend R S N))
  obtain ⟨τ', hτ'⟩ := hP
  have hevH (c : H) (y : Y) (q : Q) : ev y (c • q) = c • ev y q := ((hY _).1 ⟨y, rfl⟩).1 c q
  -- the extension of the evaluation
  have hEH (c : S ⊗[R] H) (y : Extend R S Y) (q : Extend R S Q) :
      extendEv S ev y (c • q) = c • extendEv S ev y q := by
    induction c with
    | zero => simp
    | add c c' h h' => simp only [add_smul, map_add, h, h']
    | tmul s c =>
      induction y using Extend.induction_on with
      | zero => simp
      | add y y' h h' => simp only [map_add, LinearMap.add_apply, smul_add, h, h']
      | tmul t y =>
        induction q using Extend.induction_on with
        | zero => simp
        | add q q' h h' => simp only [smul_add, map_add, h, h']
        | tmul u q => simp only [Extend.tmul_smul_tmul, extendEv_tmul, hevH, mul_left_comm t]
  have hEB (b : S ⊗[R] B) (y : Extend R S Y) (q : Extend R S Q) :
      extendEv S ev (b • y) q = b • extendEv S ev y q := by
    induction b with
    | zero => simp
    | add b b' h h' => simp only [add_smul, map_add, LinearMap.add_apply, h, h']
    | tmul s b =>
      induction y using Extend.induction_on with
      | zero => simp
      | add y y' h h' => simp only [map_add, LinearMap.add_apply, smul_add, h, h']
      | tmul t y =>
        induction q using Extend.induction_on with
        | zero => simp
        | add q q' h h' => simp only [smul_add, map_add, h, h']
        | tmul u q => simp only [Extend.tmul_smul_tmul, extendEv_tmul, hevB, mul_assoc]
  have hEA (a : S ⊗[R] A) (y : Extend R S Y) (q : Extend R S Q) :
      extendEv S ev (op a • y) q = extendEv S ev y (a • q) := by
    induction a with
    | zero => simp
    | add a a' h h' => simp only [op_add, add_smul, map_add, LinearMap.add_apply, h, h']
    | tmul s a =>
      induction y using Extend.induction_on with
      | zero => simp
      | add y y' h h' => simp only [map_add, LinearMap.add_apply, smul_add, h, h']
      | tmul t y =>
        induction q using Extend.induction_on with
        | zero => simp
        | add q q' h h' => simp only [smul_add, map_add, h, h']
        | tmul u q =>
          simp only [Extend.tmul_smul_tmul, Extend.op_tmul_smul_tmul, extendEv_tmul, hevA,
            mul_left_comm t, mul_assoc]
  have hEw (j : Fin r) (y : Extend R S Y) (q : Extend R S Q) :
      extendEv S ev (Extend.map R S (w j) y) q = extendEv S ev y ((1 ⊗ₜ e j : S ⊗[R] H) • q) := by
    induction y using Extend.induction_on with
    | zero => simp
    | add y y' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul t y =>
      induction q using Extend.induction_on with
      | zero => simp
      | add q q' h h' => simp only [smul_add, map_add, h, h']
      | tmul u q => simp only [Extend.map_tmul, Extend.tmul_smul_tmul, extendEv_tmul, hw, one_mul]
  have hEP (y : Extend R S Y) (q : Extend R S Q) : extendEv S ev y q ∈ P := by
    induction y using Extend.induction_on with
    | zero => simp
    | add y y' h h' => rw [map_add]; exact add_mem h h'
    | tmul t y =>
      induction q using Extend.induction_on with
      | zero => simp
      | add q q' h h' => rw [map_add]; exact add_mem h h'
      | tmul u q =>
        rw [extendEv_tmul]
        exact (range_map_subtype h n).le
          ⟨Extend.tmul R S (t * u) ⟨ev y q, ((hY _).1 ⟨y, rfl⟩).2 q⟩, rfl⟩
  -- a semilinear map of the values gives one of the maps
  have key (κ : S ⊗[R] H ≃+* S ⊗[R] H) (σ : Extend R S Q ≃+ Extend R S Q) (τ' : P ≃+ P)
      (hσ : ∀ c q, σ (c • q) = κ c • σ q) (hτ' : ∀ c z, τ' (c • z) = κ c • τ' z) :
      ∃ φ : Extend R S Y → Extend R S Y, ∀ y q (z : P), (z : Extend R S N) = extendEv S ev y q →
        extendEv S ev (φ y) (σ q) = τ' z := by
    have hσ' (c : S ⊗[R] H) (q : Extend R S Q) : σ.symm (c • q) = κ.symm c • σ.symm q := by
      rw [σ.symm_apply_eq, hσ, κ.apply_symm_apply, σ.apply_symm_apply]
    choose φ hφ using fun y => exists_extendEv_eq hY
      { toFun q := (τ' ⟨extendEv S ev y (σ.symm q), hEP y _⟩ : Extend R S N)
        map_add' q q' := by
          rw [← Submodule.coe_add, ← map_add]
          exact congrArg (fun z => (τ' z : Extend R S N)) (Subtype.ext (by simp))
        map_smul' c q := by
          rw [RingHom.id_apply, ← Submodule.coe_smul, ← κ.apply_symm_apply c, ← hτ',
            κ.apply_symm_apply]
          exact congrArg (fun z => (τ' z : Extend R S N)) (Subtype.ext (by simp [hσ', hEH])) }
      fun q => (range_map_subtype h n).ge (τ' _).2
    exact ⟨φ, fun y q z hz => (hφ y (σ q)).trans
      (congrArg (fun z => (τ' z : Extend R S N)) (Subtype.ext (by simp [hz])))⟩
  obtain ⟨φ, hφ⟩ := key κ σ τ' hσH fun c z => Subtype.ext (exists_smul_of_pow hτ' (hτH c) _ _ rfl)
  obtain ⟨ψ, hψ⟩ := key κ.symm σ.symm τ'.symm (fun c q => by simp [σ.symm_apply_eq, hσH])
    fun c z => by
      rw [τ'.symm_apply_eq]
      exact Subtype.ext ((exists_smul_of_pow hτ' (hτH (κ.symm c)) (τ'.symm z) _ rfl).trans
        (by simp)).symm
  have hext {y y' : Extend R S Y} (h : ∀ q, extendEv S ev y (σ q) = extendEv S ev y' (σ q)) :
      y = y' :=
    extendEv_injective hev (LinearMap.ext fun q => by simpa using h (σ.symm q))
  have hadd (y y' : Extend R S Y) : φ (y + y') = φ y + φ y' := hext fun q => by
    rw [hφ _ q (⟨_, hEP y q⟩ + ⟨_, hEP y' q⟩) (by simp), map_add τ', Submodule.coe_add,
      ← hφ y q _ rfl, ← hφ y' q _ rfl, map_add, LinearMap.add_apply]
  have hinj : Function.Injective φ := fun y y' h => extendEv_injective hev <| LinearMap.ext fun q =>
    congrArg Subtype.val (τ'.injective (Subtype.ext ((hφ y q ⟨_, hEP y q⟩ rfl).symm.trans
      (h ▸ hφ y' q ⟨_, hEP y' q⟩ rfl))))
  have hsurj : Function.Surjective φ := fun y => ⟨ψ y, hext fun q => by
    have h := hψ y (σ q) ⟨_, hEP y (σ q)⟩ rfl
    rw [σ.symm_apply_apply] at h
    rw [hφ _ q _ h.symm, τ'.apply_symm_apply]⟩
  have : SMulCommClass (S ⊗[R] B) (S ⊗[R] H) (Extend R S N) := ⟨smul_comm_extend⟩
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' φ hadd) ⟨hinj, hsurj⟩, fun b y => hext fun q => ?_,
    fun a y => hext fun q => ?_, fun j y => hext fun q => ?_⟩
  · change extendEv S ev (φ (b • y)) (σ q) = extendEv S ev (η b • φ y) (σ q)
    rw [hφ _ q ⟨_, hEP (b • y) q⟩ rfl,
      exists_smul_of_pow hτ' (hτB b) ⟨_, hEP y q⟩ _ (hEB b y q), hEB, ← hφ y q _ rfl]
  · change extendEv S ev (φ (op a • y)) (σ q) = extendEv S ev (op (θ a) • φ y) (σ q)
    rw [hφ _ q ⟨_, hEP y (a • q)⟩ (hEA a y q).symm, ← hφ y (a • q) _ rfl, hσA, hEA]
  · change extendEv S ev (φ (Extend.map R S (w j) y)) (σ q) =
      extendEv S ev (∑ k, W j k • Extend.map R S (w k) (φ y)) (σ q)
    rw [hφ _ q ⟨_, hEP y ((1 ⊗ₜ e j : S ⊗[R] H) • q)⟩ (hEw j y q).symm, ← hφ y _ _ rfl, hσH, hW,
      Finset.sum_smul, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(extendEv S ev).map_smul, LinearMap.smul_apply, hEw, hEH, hEH, ← smul_assoc, smul_tmul',
      smul_eq_mul, mul_one]

end Hom

end StatementNotions.GenusOne
