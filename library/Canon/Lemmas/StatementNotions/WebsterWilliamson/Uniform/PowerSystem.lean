import Canon.Lemmas.StatementNotions.WebsterWilliamson.ExtensionSeries
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RankOneSequences
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TorsionMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.DelayedSystem
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LocalisedSheaves

/-!
# Maps from the multiples of the powers of `ℓ`

Take the constant Weil sheaf where the transition maps are the products with `ℓ`. As an `ℓ`-adic
sheaf it has no maps to constructible complexes.

## Main result

* `WebsterWilliamson.eq_zero_of_constructibleComplex`
-/

open CategoryTheory DerivedCategory Abelian Limits

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (u : Rˣ)

variable (S F) in
/-- The identity of the members, as a map to the delayed system. -/
def constantDelay (r : R) : Weil.constantSystem S F (scalarAut (powerSystem r) u) ⟶
    (delaySystem S F R).obj (Weil.constantSystem S F (scalarAut (powerSystem r) u)) :=
  ObjectProperty.homMk
    { f := delay.lift (fun _ ↦ 𝟙 ((Weil.constantSheaf S F R).obj (.of R R))) fun m ↦
        (Category.comp_id _).trans ((congrArg (Weil.constantSheaf S F R).map
          ((powerSystem_map r (m + 1)).trans (powerSystem_map r m).symm)).trans
            (Category.id_comp _).symm)
      h := delay.hom_ext fun _ ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦
        ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))) }

theorem toDelaySystem_constantSystem (r : R) :
    (toDelaySystem S F R).app (Weil.constantSystem S F (scalarAut (powerSystem r) u)) =
      r • constantDelay S F u r :=
  ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (delay.hom_ext fun m ↦
    (congrArg (Weil.constantSheaf S F R).map (powerSystem_map r m)).trans
      (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦
        ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))))))

/-- Powers of `ℓ` kill the maps from the multiples of the powers of `ℓ` to the shifts of a
constructible `ℓ`-adic sheaf. -/
theorem torsionMaps_singleFunctor {ℓ : ℕ} {V : WeilSystem S F R}
    (hV : Weil.IsConstructible ℓ V.obj.a) : torsionMaps ((Plus.singleFunctor _ 0).obj
      (Weil.constantSystem S F (scalarAut (powerSystem (ℓ : R)) u))) ℓ
        ((Plus.singleFunctor _ 0).obj V) := by
  suffices h : torsionMaps ((singleFunctor _ 0).obj (Weil.constantSystem S F _)) ℓ
    ((singleFunctor _ 0).obj V) from torsionMaps_of_faithful Plus.ι h
  intro n f
  obtain hn | hn := lt_or_ge n 0
  · have := TStructure.t.isGE_shift ((singleFunctor _ 0).obj V) 0 n (-n) (by lia)
    exact ⟨0, by rw [pow_zero, one_smul]; exact TStructure.t.zero f 0 (-n) (by lia)⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have : HasExt.{1} (WeilSystem S F R) := hasExt_of_enoughInjectives _
    obtain ⟨x, rfl⟩ := Ext.homEquiv.surjective f
    obtain ⟨ι, hι⟩ := exists_toDelaySystem_comp hV
    have h := smul_ext_eq_zero (exists_sub_delaySystem_eq (constantDelay S F u (ℓ : R)))
      (toDelaySystem S F R) (toDelaySystem_constantSystem u (ℓ : R)) (ι := ι)
        (by rw [hι, Nat.cast_smul_eq_nsmul]) x
    refine ⟨1, ?_⟩
    rw [pow_one, ← Nat.cast_smul_eq_nsmul R]
    exact (Ext.smul_hom x _).symm.trans ((congrArg Ext.hom h).trans (Ext.zero_hom ..))

theorem powerSystem_map_eq (r : R) {m l : ℕ} (h : m ≤ l) (n : ℕ) (hn : m + n = l) :
    (powerSystem r).map (homOfLE h).op = r ^ n • 𝟙 (.of R R) := by
  subst hn
  induction n with
  | zero =>
    exact ((powerSystem r).map_id _).trans
      ((congrArg (· • 𝟙 (ModuleCat.of R R)) (pow_zero r)).trans (one_smul R _)).symm
  | succ n ih =>
    have h : (r • 𝟙 (ModuleCat.of R R)) ≫ (r ^ n • 𝟙 _) = r ^ (n + 1) • 𝟙 _ := by
      rw [Linear.smul_comp, Category.id_comp, smul_smul, pow_succ']
    exact ((powerSystem r).map_comp (homOfLE (m + n).le_succ).op
      (homOfLE (m.le_add_right n)).op).trans
        ((congrArg₂ (· ≫ ·) (powerSystem_map r _) (ih _)).trans h)

variable (S F) in
/-- The transition maps are the products with the powers of `ℓ`, up to an isomorphism. -/
theorem exists_comp_transitionMap_powerSystem (ℓ n : ℕ) :
    ∃ s : Weil.constantSystem S F (scalarAut (powerSystem (ℓ : R)) u) ⟶ (laterMembers S F R n).obj
        (Weil.constantSystem S F (scalarAut (powerSystem (ℓ : R)) u)),
      IsIso s ∧ s ≫ (transitionMap S F R n).app (Weil.constantSystem S F _) = ℓ ^ n • 𝟙 _ := by
  let M := powerSystem (ℓ : R)
  let φ : M ⟶ laterIndex n ⋙ M := NatTrans.ofOpSequence (fun _ ↦ 𝟙 (ModuleCat.of R R)) fun m ↦
    (Category.comp_id _).trans ((powerSystem_map_eq _ _ 1 rfl).trans
      ((powerSystem_map_eq _ (Nat.add_le_add_right m.le_succ n) 1 (by lia)).symm.trans
        (Category.id_comp ((laterIndex n ⋙ M).map (homOfLE m.le_succ).op)).symm))
  let s : Weil.constantSystem S F (scalarAut M u) ⟶ (laterMembers S F R n).obj
      (Weil.constantSystem S F (scalarAut M u)) :=
    constantMap (θ₂ := scalarAut (laterIndex n ⋙ M) u) S F (scalarAut_hom_comp u φ)
  refine ⟨s, ?_, ?_⟩
  · have : IsIso φ := (NatTrans.isIso_iff_isIso_app _).2 fun m ↦
      inferInstanceAs (IsIso (𝟙 (ModuleCat.of R R)))
    have : IsIso ((forgetSystem S F R).map s) :=
      inferInstanceAs (IsIso (Functor.whiskerRight φ (Weil.constantSheaf S F R)))
    exact isIso_of_reflects_iso s (forgetSystem S F R)
  · rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
    exact ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun m ↦
      ((Weil.constantSheaf S F R).map_comp (𝟙 (ModuleCat.of R R)) _).symm.trans
        ((congrArg (Weil.constantSheaf S F R).map ((Category.id_comp _).trans
          (powerSystem_map_eq _ _ n rfl))).trans (ObjectProperty.hom_ext _ (NatTrans.ext (funext
            fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))))))))

/-- The powers of `ℓ` are invertible on the `ℓ`-adic sheaf of the multiples of the powers of `ℓ`. -/
theorem eq_zero_of_smul_eq_zero {ℓ r : ℕ} {K : AdicComplex S F R}
    {f : (AdicComplex.of S F R).obj ((Plus.singleFunctor _ 0).obj
      (Weil.constantSystem S F (scalarAut (powerSystem (ℓ : R)) u))) ⟶ K}
    (hf : ℓ ^ r • f = 0) : f = 0 := by
  obtain ⟨s, hs, h⟩ := exists_comp_transitionMap_powerSystem S F u ℓ r
  let G := Plus.singleFunctor (WeilSystem S F R) 0 ⋙ AdicComplex.of S F R
  let V := Weil.constantSystem S F (scalarAut (powerSystem (ℓ : R)) u)
  let τ : (laterMembers S F R r).obj V ⟶ V := (transitionMap S F R r).app V
  have : IsIso (G.map τ) := isIso_map_transitionMap V r
  have h' : G.map s ≫ G.map τ = ℓ ^ r • 𝟙 (G.obj V) := by
    rw [← G.map_comp, ← G.map_id, ← G.map_nsmul]
    exact congrArg G.map h
  refine (cancel_epi (G.map s ≫ G.map τ)).1 ?_
  rw [comp_zero, h', Preadditive.nsmul_comp]
  exact (congrArg (ℓ ^ r • ·) (Category.id_comp f)).trans hf

end

variable [S.IsAlgebraic] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- There are no maps from the `ℓ`-adic sheaf of the multiples of the powers of `ℓ` to constructible
complexes. -/
theorem eq_zero_of_constructibleComplex [NeZero (ℓ : k)] (u : (IntegerRing E)ˣ)
    {K : AdicComplex S F (IntegerRing E)} (hK : Weil.constructibleComplex S F E K) {a : ℤ}
    (f : (AdicComplex.of S F _).obj ((Plus.singleFunctor _ 0).obj (Weil.constantSystem S F
      (scalarAut (powerSystem (ℓ : IntegerRing E)) u))) ⟶ K⟦a⟧) : f = 0 := by
  let P := (Plus.singleFunctor _ 0).obj
    (Weil.constantSystem S F (scalarAut (powerSystem (ℓ : IntegerRing E)) u))
  suffices h : Weil.constructibleComplex S F E ≤ torsionMaps ((AdicComplex.of S F _).obj P) ℓ by
    obtain ⟨m, hm⟩ := h K hK a f
    exact eq_zero_of_smul_eq_zero u hm
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
  rintro K ⟨W, hW, ⟨e⟩⟩
  exact (torsionMaps _ ℓ).prop_of_iso e (torsionMaps_map (AdicComplex.of S F _)
    (exists_smul_eq_zero_of_comp_transitionMap fun r ↦
      (exists_comp_transitionMap_powerSystem S F u ℓ r).imp fun _ ↦ And.right)
        (torsionMaps_singleFunctor u hW))

end WebsterWilliamson
