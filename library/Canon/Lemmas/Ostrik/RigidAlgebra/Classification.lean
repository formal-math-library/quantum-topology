/-
Commutative algebras in the Verlinde category and the diagrams with a twist free vertex.
-/
import Canon.Lemmas.Ostrik.FusionWalk
import Canon.Lemmas.Ostrik.LevelExistence
import Canon.Lemmas.Ostrik.LevelFamily
import Canon.Lemmas.Ostrik.RigidAlgebra.Commutative
import Canon.Lemmas.Ostrik.RigidAlgebra.RegularEquivalence
import Canon.Lemmas.Ostrik.RigidAlgebra.RestrictAlong
import Canon.Lemmas.Ostrik.RigidAlgebra.Separable
import Canon.Lemmas.Ostrik.SeparableAlgebra

/-!
# Commutative algebras at level `K`

Let `K ≥ 1` and `s = exp (π i / (2 (K + 2)))`.

* `TensorCat.Ostrik.exists_isWalk`: the multiplicities of a simple module in its translates by
  the `W c` are a walk on the fusion graph.
* `TensorCat.Ostrik.isSemisimple_and_exists_diagram`: the modules over a rigid algebra with
  trivial twist are semisimple and have a diagram of type `A`, even `D`, `E₆` or `E₈`.
* `TensorCat.Ostrik.nonempty_iso_iff_underlyingIsomorphic`: such algebras are isomorphic exactly
  when their diagrams are.
* `TensorCat.Ostrik.exists_isRigidAlgebra_isFusionGraph`: every such diagram occurs, for the
  internal endomorphisms of a twist free vertex.
-/

universe v₂ u₂ t t'

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory MonoidalLeftAction MonObj
  QuantumSl2 SmallNormGraph

namespace TensorCat.Ostrik

variable {K : ℕ} {s : ℂˣ}
  (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * ((K : ℂ) + 2))))

section Walk

variable (hℓ : 2 ≤ K + 2) (hp : IsPrimitiveRoot ((s : ℂ) ^ 4) (K + 2))
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction (VerlindeCat s) M] [ActionLinear ℂ (VerlindeCat s) M]
  [IsLocallyFinite ℂ M] [IsSemisimple M] {V : Type t} [Fintype V] {L : V → M}

include hs in
/-- The multiplicities of a simple object in its translates by the `W c` form a walk from it on
the fusion graph. -/
theorem exists_isWalk (hK : 1 ≤ K) (hind : IsIndecomposableModuleCategory (VerlindeCat s) M)
    (hL : ∀ i, Simple (L i)) (hinj : ∀ i j, Nonempty (L i ≅ L j) → i = j)
    (hex : ∀ Z : M, Simple Z → ∃ i, Nonempty (Z ≅ L i)) {G : V → V → ℕ}
    (hG : ∀ i j, Module.finrank ℂ (VerlindeCat.spinHalf s ⊙ₗ L i ⟶ L j) = G i j) (v : V) :
    ∃ N : ℕ → V → ℕ, IsWalk G v K N ∧ ∀ c ≤ K,
      Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⊙ₗ L v ⟶ L v) = N c v := by
  classical
  have oL := FSymbol.homOrthogonal_of_simple (k := ℂ) L hL hinj
  have sL : ∀ i (f : L i ⟶ L i), ∃ r : ℂ, f = r • 𝟙 (L i) := fun i f =>
    haveI := hL i; FSymbol.exists_eq_smul_id_of_simple (L i) f
  have nL : ∀ i, 𝟙 (L i) ≠ 0 := fun i => haveI := hL i; id_nonzero (L i)
  have dL := FSymbol.nonempty_decomposition_of_simple (k := ℂ) L hex
  obtain ⟨symm, -⟩ := exists_levelGraph (sq_level hs) oL sL nL dL hind
  let _ := VerlindeCat.exactPairing s
  let W : Fin (K + 1) → VerlindeCat s := fun c => VerlindeCat.weylSeq hℓ hp c
  have hX : ∀ c d : Fin (K + 1),
      Module.finrank ℂ (W c ⟶ VerlindeCat.fundamental s ⊗ W d) =
        if (c : ℕ) = d + 1 ∨ (c : ℕ) + 1 = d then 1 else 0 := fun c d =>
    VerlindeCat.finrank_hom_weylSeq_fundamental_tensor hℓ hp K rfl c d (by omega) (by omega)
  have hwalk := isWalk_fusionMult (W := W) (X := VerlindeCat.fundamental s)
    (VerlindeCat.homOrthogonal_weylSeq hℓ hp K rfl)
    (fun c f => VerlindeCat.end_weylSeq hℓ hp c f) (VerlindeCat.id_weylSeq_ne_zero hℓ hp K rfl)
    (VerlindeCat.nonempty_decomposition_weylSeq hℓ hp K rfl) oL sL nL dL hX
    (VerlindeCat.nonempty_weylSeq_zero_iso hℓ hp) hK symm v
  rw [show (fun i j => Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j)) = G from
    funext fun i => funext (hG i)] at hwalk
  refine ⟨_, hwalk, fun c hc => ?_⟩
  rw [orbitMult, dif_pos (show c < K + 1 by omega)]
  exact (dL _).some.finrank_hom_comm oL sL nL v

end Walk

section Regular

variable {A : Mon (VerlindeCat s)}

/-- The simple modules of a fusion graph contain the regular module. -/
theorem exists_iso_regular [IsSemisimple (RightMod A.X)]
    (h1 : Module.finrank ℂ (𝟙_ (VerlindeCat s) ⟶ A.X) = 1) {V : Type t} {L : V → RightMod A.X}
    (hex : ∀ Z, Simple Z → ∃ i, Nonempty (Z ≅ L i)) :
    ∃ v, Nonempty (RightMod.regular A.X ≅ L v) :=
  hex _ (RightMod.simple_regular h1)

include hs in
/-- The walk from the regular module is twist free when the twist of the algebra is trivial. -/
theorem exists_twistFree_walk [IsFiniteAbelian ℂ (RightMod A.X)] [IsSemisimple (RightMod A.X)]
    (hK : 1 ≤ K) (h1 : Module.finrank ℂ (𝟙_ (VerlindeCat s) ⟶ A.X) = 1)
    (hθ : (VerlindeCat.twist s).hom.app A.X = 𝟙 A.X) {V : Type t} [Fintype V]
    {L : V → RightMod A.X} (hL : ∀ i, Simple (L i))
    (hinj : ∀ i j, Nonempty (L i ≅ L j) → i = j)
    (hex : ∀ Z, Simple Z → ∃ i, Nonempty (Z ≅ L i)) {G : V → V → ℕ}
    (hG : ∀ i j, Module.finrank ℂ (VerlindeCat.spinHalf s ⊙ₗ L i ⟶ L j) = G i j) {v : V}
    (hv : Nonempty (RightMod.regular A.X ≅ L v)) :
    ∃ N : ℕ → V → ℕ, IsWalk G v K N ∧ TwistFree K N v := by
  have hℓ : 2 ≤ K + 2 := by omega
  have hp := isPrimitiveRoot_level_pow_four hs
  have := VerlindeCat.isFusion hℓ hp
  have := RightMod.actionLinear ℂ A.X
  have hind := RightMod.isIndecomposableModuleCategory (A := A.X) h1
  obtain ⟨N, hN, hcount⟩ := exists_isWalk hs hℓ hp hK hind hL hinj hex hG v
  obtain ⟨φ⟩ := hv
  refine ⟨N, hN, fun c hc hne => (twist_eq_id_iff hs hℓ hp A.X).1 hθ c hc ?_⟩
  rw [← hcount c hc] at hne
  rw [← RightMod.finrank_actionObj_regular_hom ℂ A.X (VerlindeCat.weylSeq hℓ hp c)
    (RightMod.regular A.X)]
  have hcongr := (Linear.homCongr ℂ
    ((actionLeft (RightMod A.X) (VerlindeCat.weylSeq hℓ hp c)).mapIso φ) φ).finrank_eq
  exact fun h => hne (hcongr.symm.trans h)

end Regular

include hs

/-- **The modules over a rigid algebra with trivial twist**: semisimple, with a diagram of
type `A`, even `D`, `E₆` or `E₈`. -/
theorem isSemisimple_and_exists_diagram (hK : 1 ≤ K) (A : Mon (VerlindeCat s))
    (hA : IsRigidAlgebra ℂ (VerlindeCat.twist s) A.X)
    (hθ : (VerlindeCat.twist s).hom.app A.X = 𝟙 A.X) :
    IsSemisimple (RightMod A.X) ∧
      ∃ (V : Type) (G : PointedGraph V), G.IsADEDiagram (K + 2) ∧
        (¬ ∃ m, 5 ≤ m ∧ Odd m ∧ G.UnderlyingIsomorphic (PointedGraph.dynkinTypeD m)) ∧
        ¬ G.UnderlyingIsomorphic (PointedGraph.dynkinTypeE 7) ∧
        IsFusionGraph ℂ (RightMod A.X) (VerlindeCat.spinHalf s) G.adj := by
  have hℓ : 2 ≤ K + 2 := by omega
  have := VerlindeCat.isFusion hℓ (isPrimitiveRoot_level_pow_four hs)
  obtain ⟨hfin, hss⟩ := RightMod.isFiniteAbelian_and_isSemisimple ℂ (hA.isCondensable hθ)
  have := RightMod.actionLinear ℂ A.X
  obtain ⟨V, G, hG, hGraph⟩ := exists_isADEDiagram_isFusionGraph (sq_level hs)
    (RightMod.isIndecomposableModuleCategory (A := A.X) hA.2.2.1)
  obtain ⟨-, -, -, L, hL, hinj, hex, -, hadj⟩ := id hGraph
  have := hG.finite
  let _ := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := exists_iso_regular hA.2.2.1 hex
  obtain ⟨N, hN, ht⟩ := exists_twistFree_walk hs hK hA.2.2.1 hθ hL hinj hex hadj hv
  exact ⟨hss, V, G, hG, (not_excluded_of_twistFree hG hK hN ht).1,
    (not_excluded_of_twistFree hG hK hN ht).2, hGraph⟩

/-- **Rigid algebras with trivial twist are isomorphic exactly when their diagrams are.** -/
theorem nonempty_iso_iff_underlyingIsomorphic (hK : 1 ≤ K) (A B : Mon (VerlindeCat s))
    (hA : IsRigidAlgebra ℂ (VerlindeCat.twist s) A.X)
    (hθA : (VerlindeCat.twist s).hom.app A.X = 𝟙 A.X)
    (hB : IsRigidAlgebra ℂ (VerlindeCat.twist s) B.X)
    (hθB : (VerlindeCat.twist s).hom.app B.X = 𝟙 B.X) {V : Type t} {W : Type t'}
    {G : PointedGraph V} {H : PointedGraph W}
    (hG : IsFusionGraph ℂ (RightMod A.X) (VerlindeCat.spinHalf s) G.adj)
    (hH : IsFusionGraph ℂ (RightMod B.X) (VerlindeCat.spinHalf s) H.adj) :
    Nonempty (A ≅ B) ↔ G.UnderlyingIsomorphic H := by
  have hℓ : 2 ≤ K + 2 := by omega
  have := VerlindeCat.isFusion hℓ (isPrimitiveRoot_level_pow_four hs)
  obtain ⟨hfinA, hssA⟩ := RightMod.isFiniteAbelian_and_isSemisimple ℂ (hA.isCondensable hθA)
  obtain ⟨hfinB, hssB⟩ := RightMod.isFiniteAbelian_and_isSemisimple ℂ (hB.isCondensable hθB)
  refine ⟨fun ⟨e⟩ => underlyingIsomorphic_of_isModuleEquivalent
    (RightMod.isModuleEquivalent_of_iso ℂ e) _ hG hH, ?_⟩
  rintro ⟨e, he⟩
  have := RightMod.actionLinear ℂ A.X
  have := RightMod.actionLinear ℂ B.X
  have hindA := RightMod.isIndecomposableModuleCategory (A := A.X) hA.2.2.1
  have hindB := RightMod.isIndecomposableModuleCategory (A := B.X) hB.2.2.1
  obtain ⟨-, -, -, L, hL, hLinj, hLex, -, hLadj⟩ := hG
  obtain ⟨-, -, -, P, hP, hPinj, hPex, -, hPadj⟩ := hH
  have := finite_of_simples ℂ L hL hLinj
  let _ := Fintype.ofFinite V
  have := finite_of_simples ℂ P hP hPinj
  let _ := Fintype.ofFinite W
  have oP := FSymbol.homOrthogonal_of_simple (k := ℂ) P hP hPinj
  have sP : ∀ i (f : P i ⟶ P i), ∃ r : ℂ, f = r • 𝟙 (P i) := fun i f =>
    haveI := hP i; FSymbol.exists_eq_smul_id_of_simple (P i) f
  have nP : ∀ i, 𝟙 (P i) ≠ 0 := fun i => haveI := hP i; id_nonzero (P i)
  have dP := FSymbol.nonempty_decomposition_of_simple (k := ℂ) P hPex
  have hHd : H.IsADEDiagram (K + 2) :=
    isADEDiagram_levelGraph (sq_level hs) oP sP nP dP hindB H fun a b => (hPadj a b).symm
  obtain ⟨v, hv⟩ := exists_iso_regular hA.2.2.1 hLex
  obtain ⟨w, hw⟩ := exists_iso_regular hB.2.2.1 hPex
  obtain ⟨N, hN, ht⟩ := exists_twistFree_walk hs hK hA.2.2.1 hθA hL hLinj hLex hLadj hv
  obtain ⟨N', hN', ht'⟩ := exists_twistFree_walk hs hK hB.2.2.1 hθB hP hPinj hPex hPadj hw
  obtain ⟨σ, hσ, hσadj⟩ := exists_automorphism_of_twistFree hHd
    (hN.relabel e.symm (fun a b => by rw [← he, e.apply_symm_apply, e.apply_symm_apply]))
    (fun n hn hne => ht n hn (by simpa using hne)) hN' ht'
  rw [Equiv.symm_symm] at hσ
  let f : V ≃ W := e.trans σ
  have hinj' : ∀ a b, Nonempty (P (f a) ≅ P (f b)) → a = b := fun a b h =>
    f.injective (hPinj _ _ h)
  have hex' : ∀ Z, Simple Z → ∃ a, Nonempty (Z ≅ P (f a)) := fun Z hZ => by
    obtain ⟨b, hb⟩ := hPex Z hZ
    exact ⟨f.symm b, by rwa [f.apply_symm_apply]⟩
  obtain ⟨Φ, hΦ, -, -, heq, hΦL⟩ := exists_equivalence_of_levelGraph (sq_level hs)
    (FSymbol.homOrthogonal_of_simple (k := ℂ) L hL hLinj)
    (fun a g => haveI := hL a; FSymbol.exists_eq_smul_id_of_simple (k := ℂ) (L a) g)
    (fun a => haveI := hL a; id_nonzero (L a))
    (FSymbol.nonempty_decomposition_of_simple (k := ℂ) L hLex) hindA
    (L' := fun a => P (f a))
    (FSymbol.homOrthogonal_of_simple (k := ℂ) _ (fun a => hP (f a)) hinj')
    (fun a g => haveI := hP (f a); FSymbol.exists_eq_smul_id_of_simple (k := ℂ) (P (f a)) g)
    (fun a => haveI := hP (f a); id_nonzero (P (f a)))
    (FSymbol.nonempty_decomposition_of_simple (k := ℂ) _ hex') hK
    (fun a b => (hPadj (f a) (f b)).trans
      ((hσadj (e a) (e b)).trans ((he a b).trans (hLadj a b).symm)))
  exact RightMod.nonempty_iso_of_regular Φ
    (Φ.mapIso hv.some ≪≫ (hΦL v).some ≪≫ eqToIso (congrArg P hσ) ≪≫ hw.some.symm)

/-- **Every diagram of type `A`, even `D`, `E₆` or `E₈` occurs.** -/
theorem exists_isRigidAlgebra_isFusionGraph (hK : 1 ≤ K) {V : Type} {G : PointedGraph V}
    (hG : G.IsADEDiagram (K + 2))
    (hD : ¬ ∃ m, 5 ≤ m ∧ Odd m ∧ G.UnderlyingIsomorphic (PointedGraph.dynkinTypeD m))
    (hE : ¬ G.UnderlyingIsomorphic (PointedGraph.dynkinTypeE 7)) :
    ∃ A : Mon (VerlindeCat s), IsRigidAlgebra ℂ (VerlindeCat.twist s) A.X ∧
      (VerlindeCat.twist s).hom.app A.X = 𝟙 A.X ∧
      IsFusionGraph ℂ (RightMod A.X) (VerlindeCat.spinHalf s) G.adj := by
  have hℓ : 2 ≤ K + 2 := by omega
  have hp := isPrimitiveRoot_level_pow_four hs
  have := VerlindeCat.isFusion hℓ hp
  have := hG.finite
  let _ := Fintype.ofFinite V
  obtain ⟨M, _, _, _, _, hM, hfin, hss, hind, hM₁, hM₂, hM₃, L, hL, hinj, hex, hM₄, hadj⟩ :=
    exists_moduleCategory_of_isADEDiagram hK s (sq_level hs) G hG
  have := hM.toActionLinear
  have sL : ∀ i (f : L i ⟶ L i), ∃ r : ℂ, f = r • 𝟙 (L i) := fun i f =>
    haveI := hL i; FSymbol.exists_eq_smul_id_of_simple (L i) f
  obtain ⟨v, hv⟩ := exists_twistFree hG hD hE
  obtain ⟨N, hN, hcount⟩ := exists_isWalk hs hℓ hp hK hind hL hinj hex hadj v
  obtain ⟨htwist, hret⟩ := hv N hN
  have hgen : ∀ n : M, ∃ (X : VerlindeCat s) (i : n ⟶ X ⊙ₗ L v) (r : X ⊙ₗ L v ⟶ n),
      i ≫ r = 𝟙 n := fun n => by
    have := hL v
    obtain ⟨X, ⟨r⟩⟩ := isGeneratedBy_of_isIndecomposableModuleCategory ℂ hind (L v) n
    exact ⟨X, r.i, r.r, r.retract⟩
  have ih : ∀ n : M, InternalHom (VerlindeCat s) (L v) n := fun n =>
    (nonempty_internalHom ℂ (L v) n).some
  let A := endMon ih
  have hdim : ∀ c ≤ K, Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ A.X) = N c v :=
    fun c hc => (finrank_hom_endMon ℂ ih _).trans (hcount c hc)
  have hone : Module.finrank ℂ (𝟙_ (VerlindeCat s) ⟶ A.X) = 1 := by
    obtain ⟨e⟩ := VerlindeCat.nonempty_weylSeq_zero_iso hℓ hp
    rw [← (Linear.homCongr ℂ e (Iso.refl A.X)).finrank_eq, hdim 0 (Nat.zero_le _), hN.zero_self]
  have hθ : (VerlindeCat.twist s).hom.app A.X = 𝟙 A.X :=
    (twist_eq_id_iff hs hℓ hp A.X).2 fun c hc hne => htwist c hc (by rwa [← hdim c hc])
  have hret' : ReturnSteps K
      (fun c (_ : Unit) => Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ A.X)) () := by
    rcases hret with h | ⟨h1, h2, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
    · exact Or.inl fun n hn => by simpa only [hdim n hn] using h n hn
    · exact Or.inr (Or.inl ⟨h1, h2, fun n hn => by simpa only [hdim n hn] using h n hn⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, fun n hn => by simpa only [hdim n hn] using h n hn⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, fun n hn => by simpa only [hdim n hn] using h n hn⟩))
  have hcomm : IsCommMonObj A.X := isCommMonObj_of_returnSteps hs hℓ hp hret'
    fun hg hg' => tensorHom_mul_ne_zero (k := ℂ) ih
      (fun f hf => exists_section_of_ne_zero (sL v) f hf) hg hg'
  have hsep : IsSeparableAlgebra A.X := isSeparableAlgebra_endMon_of_charZero ℂ ih hgen
  have hA : IsCondensable ℂ A.X := ⟨hcomm, hsep, hone⟩
  have hrib := VerlindeCat.isRibbon_twist hℓ hp
  refine ⟨A, hA.isRigidAlgebra hrib hθ, hθ, ?_⟩
  -- the modules over `A` are the category `M`
  obtain ⟨hfinA, hssA⟩ := RightMod.isFiniteAbelian_and_isSemisimple ℂ hA
  have hiso : ∀ (X : VerlindeCat s) (n : M), IsIso (tau ih X n) :=
    fun X n => isIso_tau ih X (Xᘁ) n
  have : IsIdempotentComplete M := by
    let _ := IsLocallyFinite.toAbelian ℂ M
    infer_instance
  have hadd := toRightModule_additive ℂ ih
  have hequiv : IsModuleEquivalent ℂ (VerlindeCat s) M (RightMod A.X) :=
    ⟨toRightModule ih, toRightModuleLeftLinear ih hiso, hadd, toRightModule_linear ℂ ih,
      toRightModule_isEquivalence ih (fun X => hiso X (L v)) hgen hsep⟩
  obtain ⟨U, H, -, -, -, hH⟩ :=
    (isSemisimple_and_exists_diagram hs hK A (hA.isRigidAlgebra hrib hθ) hθ).2
  obtain ⟨e, he⟩ := underlyingIsomorphic_of_isModuleEquivalent hequiv _
    (⟨hM₁, hM₂, hM₃, L, hL, hinj, hex, hM₄, hadj⟩ :
      IsFusionGraph ℂ M (VerlindeCat.spinHalf s) G.adj) hH
  obtain ⟨hA₁, hA₂, hA₃, P, hP, hPinj, hPex, ⟨oP, hPend⟩, hPadj⟩ := hH
  refine ⟨hA₁, hA₂, hA₃, fun a => P (e a), fun a => hP _, fun a b h => e.injective (hPinj _ _ h),
    fun Z hZ => ?_, ⟨fun a b h => oP (e.injective.ne h), fun a => hPend _⟩,
    fun a b => (hPadj _ _).trans (he a b)⟩
  obtain ⟨b, hb⟩ := hPex Z hZ
  exact ⟨e.symm b, by simpa using hb⟩

end TensorCat.Ostrik
