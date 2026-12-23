import Canon.Models.CofiberSpectra.Claims

namespace KPi

open unitInterval

universe u

variable {A : Type u} {t₁ t₂ : TopologicalSpace A}

/-- A generalized loop for `t₁` is one for `t₂`, if every map out of a compact Hausdorff space that
is continuous for `t₁` is continuous for `t₂`. -/
def genLoopMap (h : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : K → A),
      @Continuous K A _ t₁ g → @Continuous K A _ t₂ g)
    {N : Type} (a : A) (p : @GenLoop N A t₁ a) : @GenLoop N A t₂ a :=
  ⟨@ContinuousMap.mk (N → I) A _ t₂ (@ContinuousMap.toFun (N → I) A _ t₁ p.1)
    (h _ _ (@ContinuousMap.continuous_toFun (N → I) A _ t₁ p.1)), p.2⟩

/-- Two generalized loops homotopic rel boundary for `t₁` are so for `t₂`. -/
theorem genLoopMap_homotopic
    (h : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : K → A),
      @Continuous K A _ t₁ g → @Continuous K A _ t₂ g)
    {N : Type} (a : A) {p q : @GenLoop N A t₁ a} (hpq : @GenLoop.Homotopic N A t₁ a p q) :
    @GenLoop.Homotopic N A t₂ a (genLoopMap h a p) (genLoopMap h a q) := by
  obtain ⟨⟨pf, pc⟩, pb⟩ := p
  obtain ⟨⟨qf, qc⟩, qb⟩ := q
  obtain ⟨⟨⟨⟨F, hF⟩, h0, h1⟩, hP⟩⟩ := hpq
  exact ⟨⟨⟨⟨F, h _ F hF⟩, h0, h1⟩, hP⟩⟩

/-- The map `π_N(A, t₁) → π_N(A, t₂)` induced by the identity on cubes. -/
def piMap (h : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : K → A),
      @Continuous K A _ t₁ g → @Continuous K A _ t₂ g)
    {N : Type} (a : A) : @HomotopyGroup N A t₁ a → @HomotopyGroup N A t₂ a :=
  Quotient.map' (s₁ := @GenLoop.Homotopic.setoid A t₁ N a)
    (s₂ := @GenLoop.Homotopic.setoid A t₂ N a) (genLoopMap h a)
    (fun _ _ hpq => genLoopMap_homotopic h a hpq)

/-- If `t₁` and `t₂` have the same continuous maps out of compact Hausdorff spaces, the identity on
cubes gives a bijection `π_N(A, t₁) ≃ π_N(A, t₂)`. -/
def piEquiv (h : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : K → A),
      @Continuous K A _ t₁ g ↔ @Continuous K A _ t₂ g)
    (N : Type) (a : A) : @HomotopyGroup N A t₁ a ≃ @HomotopyGroup N A t₂ a where
  toFun := piMap (fun K _ _ _ g => (h K g).mp) a
  invFun := piMap (fun K _ _ _ g => (h K g).mpr) a
  left_inv x := Quotient.inductionOn' x fun _ => rfl
  right_inv x := Quotient.inductionOn' x fun _ => rfl

end KPi

namespace CofiberSpectra

universe u

/-- Refining a topology without changing its maps out of compact Hausdorff spaces does not change
`π_d`, class to class. -/
theorem kPi : KPiStatement.{u} := by
  intro A t₁ t₂ h a d
  refine ⟨KPi.piEquiv h (Fin d) a, fun p q hpq => ?_⟩
  obtain ⟨⟨pf, pc⟩, pb⟩ := p
  obtain ⟨⟨qf, qc⟩, qb⟩ := q
  change pf = qf at hpq
  subst hpq
  rfl

end CofiberSpectra

namespace LoopSquare

open CategoryTheory OnePoint

universe u

variable {X : TopSpectrum.{u}}

/-- The stabilization of a cube of a topological spectrum, as in its homotopy groups:
`t ↦ σ(c(t_last), p(t₁, …, t_d))`. -/
noncomputable abbrev stabLoop (Y : TopSpectrum.{u}) {d e : ℕ}
    (p : GenLoop (Fin d) (Y.X e) (Y.base e)) :
    GenLoop (Fin (d + 1)) (Y.X (e + 1)) (Y.base (e + 1)) :=
  SymmetricSpectrum.stabilizationLoop Y.base (fun n x t => Y.σ n t x)
    (fun n _ f => Y.kcont_σ n ((ContinuousMap.prodSwap).comp f)) Y.σ_base Y.σ_infty p

/-- The stabilization of a class of a topological spectrum, as in its homotopy groups. -/
noncomputable abbrev stabMap (Y : TopSpectrum.{u}) (d e : ℕ) :
    HomotopyGroup (Fin d) (Y.X e) (Y.base e) →
      HomotopyGroup (Fin (d + 1)) (Y.X (e + 1)) (Y.base (e + 1)) :=
  SymmetricSpectrum.stabilization Y.base (fun n x t => Y.σ n t x)
    (fun n _ f => Y.kcont_σ n ((ContinuousMap.prodSwap).comp f)) Y.σ_base Y.σ_infty d e

/-- A cube of a level of `L`, read as a cube of based loops of `Xₑ`. -/
def levelLoop (L : CofiberSpectra.LoopSpectrum X) (e : ℕ) {d : ℕ}
    (p : GenLoop (Fin d) (L.spectrum.X e) (L.spectrum.base e)) :
    GenLoop (Fin d) (Path (X.base e) (X.base e)) (Path.refl (X.base e)) :=
  ⟨(⟨L.level e, L.continuous_level e⟩ : C(L.spectrum.X e, Path (X.base e) (X.base e))).comp p.1,
    fun t ht => (congrArg (L.level e) (p.2 t ht)).trans (L.level_base e)⟩

/-- The `transport` on a class `[p]` is the class of `h ∘ p`. -/
theorem transport_mk {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (h : C(A, B))
    {a : A} {b : B} (hab : h a = b) (d : ℕ) (p : GenLoop (Fin d) A a) :
    CofiberSpectra.transport h hab d (Quotient.mk _ p) =
      Quotient.mk _ ⟨h.comp p.1, fun t ht => (congrArg h (p.2 t ht)).trans hab⟩ := by
  subst hab
  rfl

/-- The strict level square on cubes: the loop coordinate is first, the stabilization circle is
last, so `loopCube (ℓ ∘ ι_L p) = ι_X (loopCube (ℓ ∘ p))`. -/
theorem loopCube_stabLoop (L : CofiberSpectra.LoopSpectrum X) {d e : ℕ}
    (p : GenLoop (Fin d) (L.spectrum.X e) (L.spectrum.base e)) :
    GenLoop.loopCube (levelLoop L (e + 1) (stabLoop L.spectrum p)) =
      stabLoop X (GenLoop.loopCube (levelLoop L e p)) := by
  refine GenLoop.ext _ _ fun t => ?_
  show L.level (e + 1) (L.spectrum.σ e (SymmetricSpectrum.circleCoord.1 (Fin.tail t (Fin.last d)))
      (p (Fin.init (Fin.tail t)))) (t 0) =
    X.σ e (SymmetricSpectrum.circleCoord.1 (t (Fin.last (d + 1))))
      (L.level e (p (Fin.tail (Fin.init t))) (Fin.init t 0))
  rw [L.level_σ]
  rfl

/-- The level square on homotopy classes: the loop map after the stabilization of `L` equals the
stabilization of `X` after the loop map. -/
theorem loopMap_stabMap (L : CofiberSpectra.LoopSpectrum X) {d e : ℕ}
    (x : HomotopyGroup (Fin d) (L.spectrum.X e) (L.spectrum.base e)) :
    HomotopyGroup.loopMap (CofiberSpectra.transport ⟨L.level (e + 1), L.continuous_level (e + 1)⟩
        (L.level_base (e + 1)) (d + 1) (stabMap L.spectrum d e x)) =
      stabMap X (d + 1) e (HomotopyGroup.loopMap
        (CofiberSpectra.transport ⟨L.level e, L.continuous_level e⟩ (L.level_base e) d x)) := by
  induction x using Quotient.inductionOn with
  | h p =>
    have h₁ := transport_mk ⟨L.level (e + 1), L.continuous_level (e + 1)⟩
      (L.level_base (e + 1)) (d + 1) (stabLoop L.spectrum p)
    have h₂ := transport_mk ⟨L.level e, L.continuous_level e⟩ (L.level_base e) d p
    refine (congrArg HomotopyGroup.loopMap h₁).trans ?_
    rw [h₂]
    exact congrArg (Quotient.mk _) (loopCube_stabLoop L p)

/-- The step `j → j + 1` of the sequence of `π_k Y` is the stabilization `stabMap`. -/
theorem homotopyLevels_map_succ (Y : TopSpectrum.{u}) (k : ℤ) (j : ℕ)
    (x : (Y.homotopyLevels k).obj j) :
    (Y.homotopyLevels k).map (homOfLE (Nat.le_succ j)) x =
      Additive.ofMul (stabMap Y (k.toNat + j + 2) ((-k).toNat + j + 2) (Additive.toMul x)) := by
  unfold TopSpectrum.homotopyLevels SymmetricSpectrum.naiveLevelsOf
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

end LoopSquare

namespace LoopSquare

universe u

variable {X : Type u} [TopologicalSpace X] {x : X} {d : ℕ}

/-- On cubes, `loopCube` turns concatenation in coordinate `0` into concatenation in
coordinate `1`. -/
theorem loopCube_transAt (p q : GenLoop (Fin (d + 2)) (Path x x) (Path.refl x)) :
    GenLoop.loopCube (GenLoop.transAt 0 q p) =
      GenLoop.transAt 1 (GenLoop.loopCube q) (GenLoop.loopCube p) := by
  refine GenLoop.ext _ _ fun t => ?_
  show (GenLoop.transAt 0 q p) (Fin.tail t) (t 0) =
    GenLoop.transAt 1 (GenLoop.loopCube q) (GenLoop.loopCube p) t
  rw [GenLoop.transAt, GenLoop.transAt, GenLoop.coe_copy, GenLoop.coe_copy]
  have h1 : (1 : Fin (d + 3)) = Fin.succ 0 := rfl
  have h01 : (0 : Fin (d + 3)) ≠ Fin.succ 0 := (Fin.succ_ne_zero 0).symm
  by_cases h : (t 1 : ℝ) ≤ 1 / 2
  · have h' : (Fin.tail t 0 : ℝ) ≤ 1 / 2 := h
    rw [if_pos h', if_pos h]
    show q (Function.update (Fin.tail t) 0 _) (t 0) =
      q (Fin.tail (Function.update t 1 _)) (Function.update t 1 _ 0)
    rw [h1, Fin.tail_update_succ, Function.update_of_ne h01]
    rfl
  · have h' : ¬ (Fin.tail t 0 : ℝ) ≤ 1 / 2 := h
    rw [if_neg h', if_neg h]
    show p (Function.update (Fin.tail t) 0 _) (t 0) =
      p (Fin.tail (Function.update t 1 _)) (Function.update t 1 _ 0)
    rw [h1, Fin.tail_update_succ, Function.update_of_ne h01]
    rfl

/-- The level loop map `π_{d+2}(ΩX) → π_{d+3}(X)` is multiplicative. -/
theorem loopMap_mul (a b : HomotopyGroup (Fin (d + 2)) (Path x x) (Path.refl x)) :
    HomotopyGroup.loopMap (a * b) = HomotopyGroup.loopMap a * HomotopyGroup.loopMap b := by
  induction a using Quotient.inductionOn with
  | h p =>
  induction b using Quotient.inductionOn with
  | h q =>
  refine (congrArg HomotopyGroup.loopMap (HomotopyGroup.mul_spec (i := 0))).trans ?_
  refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := 1)).symm
  exact congrArg (Quotient.mk _) (loopCube_transAt p q)

/-- The `transport` along a based map is multiplicative on `π_{d+2}`. -/
theorem transport_mul {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (h : C(A, B))
    {a : A} {b : B} (hab : h a = b) (u v : HomotopyGroup (Fin (d + 2)) A a) :
    CofiberSpectra.transport h hab (d + 2) (u * v) =
      CofiberSpectra.transport h hab (d + 2) u * CofiberSpectra.transport h hab (d + 2) v := by
  subst hab
  induction u using Quotient.inductionOn with
  | h p =>
  induction v using Quotient.inductionOn with
  | h q =>
  refine (congrArg (CofiberSpectra.transport h rfl (d + 2))
    (HomotopyGroup.mul_spec (i := 0))).trans ?_
  refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := 0)).symm
  refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun y => ?_)
  simp only [GenLoop.transAt, GenLoop.copy, GenLoop.mk_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  split_ifs <;> rfl

/-- The level map of the naive loop isomorphism, `π_{d+2}((ΩX)ₑ) → π_{d+3}(Xₑ)`,
`x ↦ loopMap (ℓₑ)_* x`, as a homomorphism. -/
noncomputable def loopLevelHom {Y : TopSpectrum.{u}} (L : CofiberSpectra.LoopSpectrum Y) (d e : ℕ) :
    HomotopyGroup (Fin (d + 2)) (L.spectrum.X e) (L.spectrum.base e) →*
      HomotopyGroup (Fin (d + 2 + 1)) (Y.X e) (Y.base e) :=
  MonoidHom.mk' (fun u => HomotopyGroup.loopMap
      (CofiberSpectra.transport ⟨L.level e, L.continuous_level e⟩ (L.level_base e) (d + 2) u))
    fun u v => by
      rw [transport_mul, loopMap_mul]

end LoopSquare

namespace LoopSquare

open unitInterval

universe u

variable {X : TopSpectrum.{u}} (L : CofiberSpectra.LoopSpectrum X) (e : ℕ) {d : ℕ}

/-- The inverse identification composed with a continuous map out of a compact Hausdorff space
(in universe `0`) is continuous. -/
theorem continuous_level_symm_comp {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {g : K → Path (X.base e) (X.base e)} (hg : Continuous g) :
    Continuous fun z => (L.level e).symm (g z) :=
  ((L.kcont_level_symm e) (i := CompHaus.of (ULift.{u} K))
    ⟨g ∘ ULift.down, hg.comp continuous_uliftDown⟩).comp continuous_uliftUp

/-- `ℓₑ⁻¹` sends the constant loop to the basepoint. -/
theorem level_symm_refl : (L.level e).symm (Path.refl (X.base e)) = L.spectrum.base e :=
  (Equiv.symm_apply_eq _).mpr (L.level_base e).symm

/-- A cube of based loops of `Xₑ`, read as a cube of the level `(ΩX)ₑ`. -/
def levelInvLoop (q : GenLoop (Fin d) (Path (X.base e) (X.base e)) (Path.refl (X.base e))) :
    GenLoop (Fin d) (L.spectrum.X e) (L.spectrum.base e) :=
  ⟨⟨fun t => (L.level e).symm (q t), continuous_level_symm_comp L e q.1.continuous⟩,
    fun t ht => (congrArg (L.level e).symm (q.2 t ht)).trans (level_symm_refl L e)⟩

/-- `ℓₑ⁻¹` on classes, `π_d(Path) → π_d((ΩX)ₑ)`. -/
def levelInvMap :
    HomotopyGroup (Fin d) (Path (X.base e) (X.base e)) (Path.refl (X.base e)) →
      HomotopyGroup (Fin d) (L.spectrum.X e) (L.spectrum.base e) :=
  Quotient.map' (levelInvLoop L e) fun _ _ ⟨H⟩ => ⟨{
    toFun := fun z => (L.level e).symm (H z)
    continuous_toFun := continuous_level_symm_comp L e H.continuous
    map_zero_left := fun z => congrArg (L.level e).symm (H.apply_zero z)
    map_one_left := fun z => congrArg (L.level e).symm (H.apply_one z)
    prop' := fun t _ hz => congrArg (L.level e).symm (H.eq_fst t hz) }⟩

/-- `(ℓₑ)_*` after `ℓₑ⁻¹` is the identity on classes. -/
theorem transport_levelInvMap
    (y : HomotopyGroup (Fin d) (Path (X.base e) (X.base e)) (Path.refl (X.base e))) :
    CofiberSpectra.transport ⟨L.level e, L.continuous_level e⟩ (L.level_base e) d
      (levelInvMap L e y) = y := by
  induction y using Quotient.inductionOn with
  | h q =>
    refine (transport_mk _ _ d _).trans ?_
    exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => (L.level e).apply_symm_apply _)

/-- `ℓₑ⁻¹` after `(ℓₑ)_*` is the identity on classes. -/
theorem levelInvMap_transport (x : HomotopyGroup (Fin d) (L.spectrum.X e) (L.spectrum.base e)) :
    levelInvMap L e
      (CofiberSpectra.transport ⟨L.level e, L.continuous_level e⟩ (L.level_base e) d x) = x := by
  induction x using Quotient.inductionOn with
  | h p =>
    rw [transport_mk]
    exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => (L.level e).symm_apply_apply _)

/-- `(ℓₑ)_* : π_d((ΩX)ₑ) → π_d(Path)` is a bijection. -/
theorem transport_level_bijective :
    Function.Bijective
      (CofiberSpectra.transport ⟨L.level e, L.continuous_level e⟩ (L.level_base e) d) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨levelInvMap L e, levelInvMap_transport L e, transport_levelInvMap L e⟩

end LoopSquare

namespace LoopSquare

open CategoryTheory Limits

universe u

/-- Colimit inclusions agree at equal indices on heterogeneously equal elements. -/
theorem colimit_ι_heq (F : ℕ ⥤ AddCommGrpCat.{u}) {n m : ℕ} (h : n = m) (a : F.obj n)
    (b : F.obj m) (hab : HEq a b) : colimit.ι F n a = colimit.ι F m b := by
  subst h
  rw [eq_of_heq hab]

/-- `levelClass` at `e = (-k)₊ + j + 2`, `d = k₊ + j + 2` is the colimit inclusion at `j`. -/
theorem levelClass_eq (Y : TopSpectrum.{u}) (k : ℤ) (j : ℕ)
    (hd : ((k.toNat + j + 2 : ℕ) : ℤ) = k + ((-k).toNat + j + 2 : ℕ))
    (he : (-k).toNat + 2 ≤ (-k).toNat + j + 2)
    (x : HomotopyGroup (Fin (k.toNat + j + 2)) (Y.X ((-k).toNat + j + 2)) (Y.base _)) :
    CofiberSpectra.levelClass Y k hd he x =
      colimit.ι (Y.homotopyLevels k) j (Additive.ofMul x) := by
  unfold CofiberSpectra.levelClass
  exact colimit_ι_heq _ (by omega) _ _ (cast_heq _ x)

/-- The class of a stabilized element is the class of the element. -/
theorem levelClass_stab (Y : TopSpectrum.{u}) (k : ℤ) (j : ℕ)
    (hd : ((k.toNat + j + 2 : ℕ) : ℤ) = k + ((-k).toNat + j + 2 : ℕ))
    (he : (-k).toNat + 2 ≤ (-k).toNat + j + 2)
    (hd' : ((k.toNat + j + 2 + 1 : ℕ) : ℤ) = k + ((-k).toNat + j + 2 + 1 : ℕ))
    (he' : (-k).toNat + 2 ≤ (-k).toNat + j + 2 + 1)
    (x : HomotopyGroup (Fin (k.toNat + j + 2)) (Y.X ((-k).toNat + j + 2)) (Y.base _)) :
    CofiberSpectra.levelClass Y k hd' he' (stabMap Y _ _ x) =
      CofiberSpectra.levelClass Y k hd he x := by
  refine (levelClass_eq Y k (j + 1) hd' he' _).trans ?_
  refine Eq.trans ?_ (levelClass_eq Y k j hd he x).symm
  rw [← colimit.w (Y.homotopyLevels k) (homOfLE (Nat.le_succ j))]
  exact congrArg (colimit.ι (Y.homotopyLevels k) (j + 1))
    (homotopyLevels_map_succ Y k j (Additive.ofMul x)).symm

end LoopSquare
