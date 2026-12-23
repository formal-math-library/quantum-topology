import Canon.Models.CofiberSpectra.LoopCurry

namespace LoopSquare

open CategoryTheory Limits

universe u

variable {X : TopSpectrum.{u}} (L : CofiberSpectra.LoopSpectrum X) (k : ℤ)

/-- The level inverse sends the unit to the unit. -/
theorem levelInv_one (d e : ℕ) : levelInv L (d + 2) e 1 = 1 :=
  (congrArg (levelInv L (d + 2) e) (map_one (loopLevelHom L d e))).symm.trans
    (levelInv_loopMap L (d + 2) e 1)

/-- The level inverse at the index `j + 1` of the sequence of `π̂_{1+k} X`, into `π̂_k(ΩX)`. -/
noncomputable def naiveInvι (j : ℕ) :
    (X.homotopyLevels (1 + k)).obj (j + 1) ⟶ L.spectrum.homotopyGroup k :=
  AddCommGrpCat.ofHom
    { toFun := fun y => CofiberSpectra.levelClass L.spectrum k (d := (1 + k).toNat + j + 2)
        (e := (-(1 + k)).toNat + (j + 1) + 2) (by omega) (by omega)
        (levelInv L ((1 + k).toNat + j + 2) _ (Additive.toMul y))
      map_zero' := by
        have h := levelClass_mul L.spectrum k (d := (1 + k).toNat + j + 2)
          (e := (-(1 + k)).toNat + (j + 1) + 2) (by omega) (by omega) 1 1
        rw [one_mul] at h
        refine (congrArg _ (levelInv_one L ((1 + k).toNat + j) _)).trans ?_
        exact left_eq_add.mp h
      map_add' := fun x y => by
        refine (congrArg _ (levelInv_mul L ((1 + k).toNat + j) _
          (Additive.toMul x) (Additive.toMul y))).trans ?_
        exact levelClass_mul L.spectrum k _ _ _ _ }

/-- The class of a level inverse, at the index `j + 1`. -/
theorem naiveInvι_apply (j : ℕ) (y : (X.homotopyLevels (1 + k)).obj (j + 1)) :
    naiveInvι L k j y = CofiberSpectra.levelClass L.spectrum k (d := (1 + k).toNat + j + 2)
      (e := (-(1 + k)).toNat + (j + 1) + 2) (by omega) (by omega)
      (levelInv L ((1 + k).toNat + j + 2) _ (Additive.toMul y)) :=
  rfl

/-- The level inverses commute with the stabilizations. -/
theorem naiveInvι_succ (j : ℕ) :
    (X.homotopyLevels (1 + k)).map (homOfLE (Nat.le_succ (j + 1))) ≫ naiveInvι L k (j + 1) =
      naiveInvι L k j := by
  ext y
  refine (congrArg (naiveInvι L k (j + 1)) (homotopyLevels_map_succ X (1 + k) (j + 1) y)).trans ?_
  refine (congrArg (CofiberSpectra.levelClass L.spectrum k (d := (1 + k).toNat + (j + 1) + 2)
      (e := (-(1 + k)).toNat + (j + 1 + 1) + 2) (by omega) (by omega))
    (levelInv_stabMap L ((1 + k).toNat + j + 2) ((-(1 + k)).toNat + (j + 1) + 2)
      (Additive.toMul y))).trans ?_
  exact levelClass_stabMap L.spectrum k (by omega) (by omega) (by omega) (by omega) _

/-- The component at `j` of the inverse: one stabilization, then the level inverse. -/
noncomputable def naiveInvComp (j : ℕ) :
    (X.homotopyLevels (1 + k)).obj j ⟶ L.spectrum.homotopyGroup k :=
  (X.homotopyLevels (1 + k)).map (homOfLE (Nat.le_succ j)) ≫ naiveInvι L k j

/-- The cocone of the level inverses on the sequence of `π̂_{1+k} X`. -/
noncomputable def naiveInvCocone : Cocone (X.homotopyLevels (1 + k)) where
  pt := L.spectrum.homotopyGroup k
  ι := NatTrans.ofSequence (fun j => naiveInvComp L k j) fun j => by
    rw [Functor.const_obj_map]
    exact (congrArg ((X.homotopyLevels (1 + k)).map (homOfLE (Nat.le_succ j)) ≫ ·)
      (naiveInvι_succ L k j)).trans (Category.comp_id _).symm

/-- The inverse `π̂_{1+k} X → π̂_k(ΩX)` of the naive loop map. -/
noncomputable def naiveLoopInv : X.homotopyGroup (1 + k) ⟶ L.spectrum.homotopyGroup k :=
  colimit.desc _ (naiveInvCocone L k)

end LoopSquare

namespace LoopSquare

open CategoryTheory Limits

universe u

variable {X : TopSpectrum.{u}} (L : CofiberSpectra.LoopSpectrum X) (k : ℤ)

/-- The inverse sends the class of `y ∈ π_{d+1}(Xₑ)` to the class of `ℓₑ⁻¹ (loopInv y)`, whenever
`e` is high enough for `π̂_k(ΩX)`. -/
theorem naiveLoopInv_levelClass (d e : ℕ) (hd : ((d + 1 : ℕ) : ℤ) = 1 + k + e)
    (he : (-(1 + k)).toNat + 2 ≤ e) (hd₀ : (d : ℤ) = k + e) (he₀ : (-k).toNat + 2 ≤ e)
    (y : HomotopyGroup (Fin (d + 1)) (X.X e) (X.base e)) :
    naiveLoopInv L k (CofiberSpectra.levelClass X (1 + k) hd he y) =
      CofiberSpectra.levelClass L.spectrum k hd₀ he₀ (levelInv L d e y) := by
  obtain ⟨j, rfl⟩ : ∃ j, e = (-(1 + k)).toNat + j + 2 := ⟨e - ((-(1 + k)).toNat + 2), by omega⟩
  obtain rfl : d = (1 + k).toNat + j + 1 := by omega
  refine (congrArg (naiveLoopInv L k) (levelClass_eq X (1 + k) j hd he y)).trans ?_
  refine (ConcreteCategory.congr_hom (colimit.ι_desc (naiveInvCocone L k) j)
    (Additive.ofMul y)).trans ?_
  refine (congrArg (naiveInvι L k j)
    (homotopyLevels_map_succ X (1 + k) j (Additive.ofMul y))).trans ?_
  refine (congrArg (CofiberSpectra.levelClass L.spectrum k (d := (1 + k).toNat + j + 2)
      (e := (-(1 + k)).toNat + (j + 1) + 2) (by omega) (by omega))
    (levelInv_stabMap L ((1 + k).toNat + j + 1) ((-(1 + k)).toNat + j + 2) y)).trans ?_
  exact levelClass_stabMap L.spectrum k hd₀ he₀ _ _ _

/-- The naive loop map after its inverse is the identity of `π̂_k(ΩX)`. -/
theorem naiveLoopHom_inv : naiveLoopHom L k ≫ naiveLoopInv L k = 𝟙 _ := by
  refine colimit.hom_ext fun j => ?_
  ext x
  refine (congrArg (naiveLoopInv L k)
    (ConcreteCategory.congr_hom (colimit.ι_desc (naiveLoopCocone L k) j) x)).trans ?_
  refine (naiveLoopInv_levelClass L k _ _ (by omega) (by omega) (by omega) (by omega) _).trans ?_
  refine (congrArg (CofiberSpectra.levelClass L.spectrum k (by omega) (by omega))
    (levelInv_loopMap L (k.toNat + j + 2) ((-k).toNat + j + 2) (Additive.toMul x))).trans ?_
  exact levelClass_eq L.spectrum k j _ _ _

/-- The inverse after the naive loop map is the identity of `π̂_{1+k} X`. -/
theorem naiveLoopInv_hom : naiveLoopInv L k ≫ naiveLoopHom L k = 𝟙 _ := by
  refine colimit.hom_ext fun j => ?_
  ext y
  have h₁ : naiveLoopInv L k (colimit.ι (X.homotopyLevels (1 + k)) j y) =
      CofiberSpectra.levelClass L.spectrum k (d := (1 + k).toNat + j + 2)
        (e := (-(1 + k)).toNat + (j + 1) + 2) (by omega) (by omega)
        (levelInv L _ _ (stabMap X _ _ (Additive.toMul y))) :=
    (ConcreteCategory.congr_hom (colimit.ι_desc (naiveInvCocone L k) j) y).trans
      (congrArg (naiveInvι L k j) (homotopyLevels_map_succ X (1 + k) j y))
  refine (congrArg (naiveLoopHom L k) h₁).trans ?_
  refine (naiveLoopHom_levelClass L k _ _ _ _ (by omega) (by omega) _).trans ?_
  refine (congrArg (CofiberSpectra.levelClass X (1 + k) (by omega) (by omega))
    (loopMap_levelInv L _ _ _)).trans ?_
  refine (levelClass_stabMap X (1 + k) (d := (1 + k).toNat + j + 2)
    (e := (-(1 + k)).toNat + j + 2) (by omega) (by omega) _ _ _).trans ?_
  exact levelClass_eq X (1 + k) j _ _ _

/-- The naive loop isomorphism `α : π̂_k(ΩX) ≅ π̂_{1+k} X`. -/
noncomputable def naiveLoopIso : L.spectrum.homotopyGroup k ≅ X.homotopyGroup (1 + k) where
  hom := naiveLoopHom L k
  inv := naiveLoopInv L k
  hom_inv_id := naiveLoopHom_inv L k
  inv_hom_id := naiveLoopInv_hom L k

end LoopSquare

namespace CofiberSpectra

universe u

/-- The naive loop statement (2.4): `α` is the naive loop isomorphism, and it sends the
class of `x` to the class of `loopMap (ℓₑ)_* x`. -/
theorem naiveLoop : NaiveLoopStatement.{u} := fun _ L k =>
  ⟨LoopSquare.naiveLoopIso L k, fun d e hd he hd' he' x =>
    LoopSquare.naiveLoopHom_levelClass L k d e hd he hd' he' x⟩

/-- The same statement, unfolded; the same term proves it, so the two forms agree. -/
theorem naiveLoop_unfolded :
    ∀ (X : TopSpectrum.{u}) (L : LoopSpectrum X) (k : ℤ),
      ∃ α : L.spectrum.homotopyGroup k ≅ X.homotopyGroup (1 + k),
        ∀ (d e : ℕ) (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e)
          (hd' : ((d + 1 : ℕ) : ℤ) = 1 + k + e) (he' : (-(1 + k)).toNat + 2 ≤ e)
          (x : HomotopyGroup (Fin d) (L.spectrum.X e) (L.spectrum.base e)),
          α.hom (levelClass L.spectrum k hd he x) = levelClass X (1 + k) hd' he'
            (HomotopyGroup.loopMap
              (transport ⟨L.level e, L.continuous_level e⟩ (L.level_base e) d x)) :=
  naiveLoop

/-- The named implication: the level loop map (2.3) being bijective gives the naive loop
isomorphism. The proof does not need the hypothesis, as the level inverses are built by hand. -/
theorem naiveLoop_of_loopMapBijective :
    LoopMapBijectiveStatement.{u} → NaiveLoopStatement.{u} :=
  fun _ => naiveLoop

end CofiberSpectra

namespace SuspSquare

open CategoryTheory OnePoint LoopSquare

universe u

section Cube

variable {X : Type u} [TopologicalSpace X] {x : X} {d : ℕ}

/-- On cubes, `suspCube` turns concatenation in coordinate `0` into concatenation in
coordinate `1`. -/
theorem suspCube_transAt (p q : GenLoop (Fin (d + 2)) X x) :
    GenLoop.suspCube (GenLoop.transAt 0 q p) =
      GenLoop.transAt 1 (GenLoop.suspCube q) (GenLoop.suspCube p) := by
  refine GenLoop.ext _ _ fun t => ?_
  show Quot.mk _ ((GenLoop.transAt 0 q p) (Fin.tail t), t 0) =
    GenLoop.transAt 1 (GenLoop.suspCube q) (GenLoop.suspCube p) t
  rw [GenLoop.transAt, GenLoop.transAt, GenLoop.coe_copy, GenLoop.coe_copy]
  have h1 : (1 : Fin (d + 3)) = Fin.succ 0 := rfl
  have h01 : (0 : Fin (d + 3)) ≠ Fin.succ 0 := (Fin.succ_ne_zero 0).symm
  by_cases h : (t 1 : ℝ) ≤ 1 / 2
  · have h' : (Fin.tail t 0 : ℝ) ≤ 1 / 2 := h
    rw [if_pos h', if_pos h]
    show Quot.mk _ (q (Function.update (Fin.tail t) 0 _), t 0) =
      Quot.mk _ (q (Fin.tail (Function.update t 1 _)), Function.update t 1 _ 0)
    rw [h1, Fin.tail_update_succ, Function.update_of_ne h01]
    rfl
  · have h' : ¬ (Fin.tail t 0 : ℝ) ≤ 1 / 2 := h
    rw [if_neg h', if_neg h]
    show Quot.mk _ (p (Function.update (Fin.tail t) 0 _), t 0) =
      Quot.mk _ (p (Fin.tail (Function.update t 1 _)), Function.update t 1 _ 0)
    rw [h1, Fin.tail_update_succ, Function.update_of_ne h01]
    rfl

/-- The level suspension map `π_{d+2}(X) → π_{d+3}(S¹ ∧ X)` is multiplicative. -/
theorem suspMap_mul (a b : HomotopyGroup (Fin (d + 2)) X x) :
    HomotopyGroup.suspMap (a * b) = HomotopyGroup.suspMap a * HomotopyGroup.suspMap b := by
  induction a using Quotient.inductionOn with
  | h p =>
  induction b using Quotient.inductionOn with
  | h q =>
  refine (congrArg HomotopyGroup.suspMap (HomotopyGroup.mul_spec (i := 0))).trans ?_
  refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := 1)).symm
  exact congrArg (Quotient.mk _) (suspCube_transAt p q)

end Cube

variable {X : TopSpectrum.{u}} (S : CofiberSpectra.SuspSpectrum X)

/-- The level suspension map `π_d(Xₑ) → π_{d+1}((S¹ ∧ X)ₑ)`, `x ↦ (sₑ)_* suspMap x`. -/
def suspLevel (d e : ℕ) :
    HomotopyGroup (Fin d) (X.X e) (X.base e) →
      HomotopyGroup (Fin (d + 1)) (S.spectrum.X e) (S.spectrum.base e) :=
  fun x => CofiberSpectra.transport ⟨S.level e, (S.level e).continuous⟩ (S.level_base e) (d + 1)
    (HomotopyGroup.suspMap x)

/-- The strict level square on cubes: the suspension coordinate is first, the stabilization
circle is last. -/
theorem suspCube_stabLoop {d e : ℕ} (p : GenLoop (Fin d) (X.X e) (X.base e)) :
    (⟨S.level (e + 1), (S.level (e + 1)).continuous⟩ :
        C(CofiberSpectra.SuspCarrier (X.base (e + 1)), S.spectrum.X (e + 1))).comp
        (GenLoop.suspCube (stabLoop X p)).1 =
      (stabLoop S.spectrum ⟨(⟨S.level e, (S.level e).continuous⟩ :
        C(CofiberSpectra.SuspCarrier (X.base e), S.spectrum.X e)).comp (GenLoop.suspCube p).1,
        fun t ht => (congrArg (S.level e) ((GenLoop.suspCube p).2 t ht)).trans
          (S.level_base e)⟩).1 := by
  refine ContinuousMap.ext fun t => ?_
  show S.level (e + 1) (Quot.mk _ (X.σ e (SymmetricSpectrum.circleCoord.1 (Fin.tail t (Fin.last d)))
      (p (Fin.init (Fin.tail t))), t 0)) =
    S.spectrum.σ e (SymmetricSpectrum.circleCoord.1 (t (Fin.last (d + 1))))
      (S.level e (Quot.mk _ (p (Fin.tail (Fin.init t)), Fin.init t 0)))
  rw [S.level_σ]
  rfl

/-- The level square on homotopy classes: the level suspension map commutes with the
stabilizations. -/
theorem suspLevel_stabMap {d e : ℕ} (x : HomotopyGroup (Fin d) (X.X e) (X.base e)) :
    suspLevel S (d + 1) (e + 1) (stabMap X d e x) =
      stabMap S.spectrum (d + 1) e (suspLevel S d e x) := by
  induction x using Quotient.inductionOn with
  | h p =>
    refine (transport_mk _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (stabMap S.spectrum (d + 1) e)
      (transport_mk _ _ _ (GenLoop.suspCube p))).symm
    exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t =>
      congrArg (fun f : C(Fin (d + 1 + 1) → unitInterval, S.spectrum.X (e + 1)) => f t)
        (suspCube_stabLoop S p))

/-- The level suspension map, as a homomorphism `π_{d+2}(Xₑ) →* π_{d+3}((S¹ ∧ X)ₑ)`. -/
noncomputable def suspLevelHom (d e : ℕ) :
    HomotopyGroup (Fin (d + 2)) (X.X e) (X.base e) →*
      HomotopyGroup (Fin (d + 2 + 1)) (S.spectrum.X e) (S.spectrum.base e) :=
  MonoidHom.mk' (suspLevel S (d + 2) e) fun u v => by
    unfold suspLevel
    rw [suspMap_mul, transport_mul]

end SuspSquare

namespace SuspSquare

open CategoryTheory Limits LoopSquare

universe u

variable {X : TopSpectrum.{u}} (S : CofiberSpectra.SuspSpectrum X) (k : ℤ)

/-- The component at `j` of the naive suspension map: `x ↦ [(sₑ)_* suspMap x]` in
`π̂_{1+k}(S¹ ∧ X)`, `e = (-k)₊ + j + 2`. -/
noncomputable def naiveSuspι (j : ℕ) :
    (X.homotopyLevels k).obj j ⟶ S.spectrum.homotopyGroup (1 + k) :=
  AddCommGrpCat.ofHom
    { toFun := fun x => CofiberSpectra.levelClass S.spectrum (1 + k) (d := k.toNat + j + 2 + 1)
        (e := (-k).toNat + j + 2) (by omega) (by omega)
        (suspLevelHom S (k.toNat + j) ((-k).toNat + j + 2) (Additive.toMul x))
      map_zero' := by
        have h := levelClass_mul S.spectrum (1 + k) (d := k.toNat + j + 2 + 1)
          (e := (-k).toNat + j + 2) (by omega) (by omega) 1 1
        rw [one_mul] at h
        refine (congrArg _ (map_one _)).trans ?_
        exact left_eq_add.mp h
      map_add' := fun x y => by
        refine (congrArg _ (map_mul _ (Additive.toMul x) (Additive.toMul y))).trans ?_
        exact levelClass_mul S.spectrum (1 + k) _ _ _ _ }

/-- The components commute with the stabilizations: the strict level square. -/
theorem naiveSuspι_succ (j : ℕ) :
    (X.homotopyLevels k).map (homOfLE (Nat.le_succ j)) ≫ naiveSuspι S k (j + 1) =
      naiveSuspι S k j := by
  ext x
  refine (congrArg (fun z => CofiberSpectra.levelClass S.spectrum (1 + k)
      (d := k.toNat + (j + 1) + 2 + 1) (e := (-k).toNat + (j + 1) + 2) (by omega) (by omega)
      (suspLevelHom S (k.toNat + (j + 1)) ((-k).toNat + (j + 1) + 2) (Additive.toMul z)))
    (homotopyLevels_map_succ X k j x)).trans ?_
  refine (congrArg (CofiberSpectra.levelClass S.spectrum (1 + k) (d := k.toNat + (j + 1) + 2 + 1)
      (e := (-k).toNat + (j + 1) + 2) (by omega) (by omega))
    (suspLevel_stabMap S (d := k.toNat + j + 2) (e := (-k).toNat + j + 2)
      (Additive.toMul x))).trans ?_
  exact levelClass_stabMap S.spectrum (1 + k) (by omega) (by omega) (by omega) (by omega) _

/-- The cocone on the sequence of `π̂_k X` with apex `π̂_{1+k}(S¹ ∧ X)`. -/
noncomputable def naiveSuspCocone : Cocone (X.homotopyLevels k) where
  pt := S.spectrum.homotopyGroup (1 + k)
  ι := NatTrans.ofSequence (fun j => naiveSuspι S k j) fun j => by
    rw [Functor.const_obj_map]
    exact (naiveSuspι_succ S k j).trans (Category.comp_id _).symm

/-- The naive suspension map `π̂_k X → π̂_{1+k}(S¹ ∧ X)`, built from the level suspension
maps. -/
noncomputable def naiveSuspHom : X.homotopyGroup k ⟶ S.spectrum.homotopyGroup (1 + k) :=
  colimit.desc _ (naiveSuspCocone S k)

/-- The naive suspension map sends the class of `x ∈ π_d(Xₑ)` to the class of
`(sₑ)_* suspMap x`: the clause of the naive suspension statement. -/
theorem naiveSuspHom_levelClass (d e : ℕ) (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e)
    (hd' : ((d + 1 : ℕ) : ℤ) = 1 + k + e) (he' : (-(1 + k)).toNat + 2 ≤ e)
    (x : HomotopyGroup (Fin d) (X.X e) (X.base e)) :
    naiveSuspHom S k (CofiberSpectra.levelClass X k hd he x) =
      CofiberSpectra.levelClass S.spectrum (1 + k) hd' he'
      (CofiberSpectra.transport ⟨S.level e, (S.level e).continuous⟩ (S.level_base e) (d + 1)
        (HomotopyGroup.suspMap x)) := by
  obtain ⟨i, rfl⟩ : ∃ i, e = (-k).toNat + i + 2 := ⟨e - ((-k).toNat + 2), by omega⟩
  obtain rfl : d = k.toNat + i + 2 := by omega
  rw [levelClass_eq X k i hd he x]
  refine (ConcreteCategory.congr_hom (colimit.ι_desc (naiveSuspCocone S k) i)
    (Additive.ofMul x)).trans ?_
  rfl

end SuspSquare

namespace CofiberSpectra

universe u

/-- The naive suspension statement: the naive suspension map is a homomorphism sending
the class of `x` to the class of `suspMap x`. -/
theorem naiveSusp : NaiveSuspStatement.{u} := fun _ S k =>
  ⟨SuspSquare.naiveSuspHom S k, fun d e hd he hd' he' x =>
    SuspSquare.naiveSuspHom_levelClass S k d e hd he hd' he' x⟩

/-- The same statement, unfolded; the same term proves it, so the two forms agree. -/
theorem naiveSusp_unfolded :
    ∀ (X : TopSpectrum.{u}) (S : SuspSpectrum X) (k : ℤ),
      ∃ φ : X.homotopyGroup k ⟶ S.spectrum.homotopyGroup (1 + k),
        ∀ (d e : ℕ) (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e)
          (hd' : ((d + 1 : ℕ) : ℤ) = 1 + k + e) (he' : (-(1 + k)).toNat + 2 ≤ e)
          (x : HomotopyGroup (Fin d) (X.X e) (X.base e)),
          φ (levelClass X k hd he x) = levelClass S.spectrum (1 + k) hd' he'
            (transport ⟨S.level e, (S.level e).continuous⟩ (S.level_base e) (d + 1)
              (HomotopyGroup.suspMap x)) :=
  naiveSusp

end CofiberSpectra
