/-
Highest weights found from a vector killed by the loops vanishing at zero.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.Decomposition
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Properties

/-!
# Highest weights below a top vector

In a module of level `K` with locally nilpotent root loops a vector killed by the loops vanishing
at zero lies in a finite-dimensional representation of `sl_N` by constants.  So a form which does
not kill it is not killed on some integrable module mapped into this one.

## Main definitions

* `LieAlgebra.AffineLaurent.constRep`: the constant loops.

## Main results

* `FarTopology.ConformalBlocks.exists_hom_of_kill`: the integrable module.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.AffineLaurent QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The constant loops act as a representation of `g`. -/
def constRep (ρ : LevelModule hκ hκs ℓ M) : g →ₗ⁅ℂ⁆ Module.End ℂ M where
  toLinearMap := ρ.toLieHom.toLinearMap ∘ₗ loop hκ hκs ∘ₗ
    TensorProduct.mk ℂ (LaurentSeries ℂ) g 1
  map_lie' {x y} := by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.comp_apply,
      TensorProduct.mk_apply, LieHom.coe_toLinearMap]
    rw [← LieHom.map_lie, loop_one_lie_loop]

/-- The constant loops, written out. -/
theorem constRep_apply (ρ : LevelModule hκ hκs ℓ M) (x : g) :
    constRep ρ x = op ρ 1 x := rfl

end LieAlgebra.AffineLaurent

namespace FarTopology.ConformalBlocks

variable {n K : ℕ} (hN : 2 ≤ n + 2)
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  (π : LevelModule (slTraceForm_lieInvariant (n + 2)) (slTraceForm_isSymm (n + 2)) (K : ℂ) M)

/-- A vector killed by the loops vanishing at zero lies in a finite-dimensional space of such
vectors which is stable under the constants. -/
theorem exists_finite_stable_killed
    (hnil : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : M),
      ∃ k, (π.toLieHom (rootLoop _ _ i j h m) ^ k) w = 0)
    {z : M} (hz : ∀ f, VanishesBelow 1 f → ∀ x, op π f x z = 0) :
    ∃ V : Submodule ℂ M, V.FG ∧ z ∈ V ∧ (∀ x, ∀ u ∈ V, constRep π x u ∈ V) ∧
      ∀ u ∈ V, ∀ f, VanishesBelow 1 f → ∀ x, op π f x u = 0 := by
  classical
  let y : {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2} ⊕
      {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2} → sl (Fin (n + 2)) ℂ :=
    Sum.elim (fun p => single p.1.1 p.1.2 p.2 (1 : ℂ)) fun p => mixedMatrix p.1.1 p.1.2 p.2
  have htop : (⊥ : Submodule ℂ (sl (Fin (n + 2)) ℂ)) ⊔ Submodule.span ℂ (Set.range y) = ⊤ := by
    rw [bot_sup_eq, eq_top_iff, ← span_single_union_mixedMatrix_eq_top]
    refine Submodule.span_mono ?_
    rintro _ (⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩)
    exacts [⟨Sum.inl ⟨(i, j), h⟩, rfl⟩, ⟨Sum.inr ⟨(i, j), h⟩, rfl⟩]
  obtain ⟨V, hV, hzV, hstab⟩ := exists_fg_stable π (v := z)
    (fun f x hf => hz f (fun k hk => hf k (by omega)) x)
    (b := ⊥) (fun x hx => ⟨0, by simp [(Submodule.mem_bot ℂ).1 hx]⟩) y htop fun p w => by
      rcases p with p | p
      · have h := hnil p.1.1 p.1.2 p.2 0 w
        rwa [rootLoop_zero] at h
      · have h := exists_pow_mixedMatrix_apply_eq_zero π (fun _ _ => rfl) hnil p.1.1 p.1.2 p.2 0 w
        rwa [HahnSeries.single_zero_one] at h
  let Z : Submodule ℂ M := ⨅ (p : {f // VanishesBelow 1 f} × sl (Fin (n + 2)) ℂ),
    LinearMap.ker (op π p.1.1 p.2)
  have hmemZ : ∀ u, u ∈ Z ↔ ∀ f, VanishesBelow 1 f → ∀ x, op π f x u = 0 := fun u => by
    simp only [Z, Submodule.mem_iInf, LinearMap.mem_ker]
    exact ⟨fun h f hf x => h (⟨f, hf⟩, x), fun h p => h p.1.1 p.1.2 p.2⟩
  refine ⟨V ⊓ Z, ?_, ⟨hzV, (hmemZ z).2 hz⟩, fun x u hu => ⟨?_, (hmemZ _).2 fun f hf y => ?_⟩,
    fun u hu => (hmemZ u).1 hu.2⟩
  · have : FiniteDimensional ℂ V := Module.Finite.iff_fg.2 hV
    exact Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le inf_le_left)
  · exact hstab 1 (fun k hk => by simp [HahnSeries.coeff_one, hk.ne]) x u hu.1
  · rw [constRep_apply, op, op, loop_loop_apply, (hmemZ u).1 hu.2 f hf y, map_zero, zero_add,
      mul_one, (hmemZ u).1 hu.2 f hf _, zero_add,
      hf.residue_eq_zero (fun k hk => by simp [HahnSeries.coeff_one, hk.ne])
        (by omega : (0:ℤ) < 1 + 0),
      mul_zero, zero_mul, zero_smul]

/-- A form not killing a finite stable subspace does not kill an irreducible one in it. -/
theorem exists_irreducible_not_killed {V : Submodule ℂ M} (hV : V.FG)
    (hstab : ∀ x, ∀ u ∈ V, constRep π x u ∈ V)
    {W : Type*} [AddCommGroup W] [Module ℂ W] {F : M →ₗ[ℂ] W} (hF : ∃ u ∈ V, F u ≠ 0) :
    ∃ S ≤ V, (∀ x, ∀ u ∈ S, constRep π x u ∈ S) ∧
      (∀ T ≤ S, (∀ x, ∀ u ∈ T, constRep π x u ∈ T) → T = ⊥ ∨ T = S) ∧ ∃ u ∈ S, F u ≠ 0 := by
  have : FiniteDimensional ℂ V := Module.Finite.iff_fg.2 hV
  let R : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V := LieHom.restrictEnd (constRep π) hstab
  -- the largest stable subspace killed by the form, and a stable complement
  let T : Submodule ℂ V := sSup {S | (∀ x, ∀ u ∈ S, R x u ∈ S) ∧
    S ≤ LinearMap.ker (F ∘ₗ V.subtype)}
  have hTker : T ≤ LinearMap.ker (F ∘ₗ V.subtype) := sSup_le fun S hS => hS.2
  have hTst : ∀ x, ∀ u ∈ T, R x u ∈ T := by
    intro x u hu
    suffices T ≤ T.comap (R x) from this hu
    exact sSup_le fun S hS u hu => le_sSup (a := S) hS (hS.1 x u hu)
  obtain ⟨C, hCst, hC⟩ := exists_stable_isCompl_pair
    (R.comp (LieHom.fst ℂ (sl (Fin (n + 2)) ℂ) (sl (Fin (n + 2)) ℂ))) (U := T)
    fun p u hu => hTst p.1 u hu
  have hCne : C ≠ ⊥ := fun h0 => by
    have hT : T = ⊤ := by simpa [h0] using hC.sup_eq_top
    obtain ⟨u, hu, hFu⟩ := hF
    exact hFu (LinearMap.mem_ker.1 (hTker (hT ▸ Submodule.mem_top : (⟨u, hu⟩ : V) ∈ T)))
  obtain ⟨S, ⟨hS0, hSC, hSst⟩, hmin⟩ := (wellFounded_lt (α := Submodule ℂ V)).has_min
    {S | S ≠ ⊥ ∧ S ≤ C ∧ ∀ x, ∀ u ∈ S, R x u ∈ S}
    ⟨C, hCne, le_rfl, fun x u hu => hCst (x, x) u hu⟩
  refine ⟨S.map V.subtype, Submodule.map_subtype_le _ _, ?_, fun U hU hUst => ?_, ?_⟩
  · rintro x _ ⟨u, hu, rfl⟩
    exact ⟨R x u, hSst x u hu, rfl⟩
  · rcases eq_or_ne U ⊥ with h0 | h0
    · exact Or.inl h0
    have hUV : U ≤ LinearMap.range V.subtype := hU.trans (Submodule.map_mono le_top |>.trans
      (Submodule.map_top _).le)
    have hUS : U.comap V.subtype ≤ S := (Submodule.comap_mono hU).trans
      (Submodule.comap_map_eq_of_injective V.subtype_injective S).le
    have hback : (U.comap V.subtype).map V.subtype = U := Submodule.map_comap_eq_self hUV
    refine Or.inr ?_
    rcases hUS.lt_or_eq with h | h
    · exact absurd h (hmin _ ⟨fun hb => h0 (by rw [← hback, hb, Submodule.map_bot]),
        hUS.trans hSC, fun x u hu => hUst x u.1 hu⟩)
    · rw [← hback, h]
  · by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    have hST : S ≤ T := le_sSup ⟨hSst, fun u hu => hno _ ⟨u, hu, rfl⟩⟩
    exact hS0 ((Submodule.eq_bot_iff S).2 fun u hu =>
      (Submodule.mem_bot ℂ).1 (hC.inf_eq_bot.le ⟨hST hu, hSC hu⟩))

/-- An irreducible finite space of vectors killed by the loops vanishing at zero is in the image of
an integrable module, whose highest vector goes to a highest vector of the space. -/
theorem exists_hom_of_irreducible
    (hnil : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : M),
      ∃ k, (π.toLieHom (rootLoop _ _ i j h m) ^ k) w = 0)
    {S : Submodule ℂ M} (hS : S.FG) (hne : S ≠ ⊥) (hst : ∀ x, ∀ u ∈ S, constRep π x u ∈ S)
    (hirr : ∀ T ≤ S, (∀ x, ∀ u ∈ T, constRep π x u ∈ T) → T = ⊥ ∨ T = S)
    (hkill : ∀ u ∈ S, ∀ f, VanishesBelow 1 f → ∀ x, op π f x u = 0) :
    ∃ (w : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) (G : slModule hN w →ₗ[ℂ] M),
      (∀ f x m, G (op (slRep hN w) f x m) = op π f x (G m)) ∧ S ≤ LinearMap.range G ∧
      ∃ z ∈ S, z ≠ 0 ∧ (∀ (a b : Fin (n + 2)) (h : a ≠ b), a < b →
          op π 1 (single a b h (1 : ℂ)) z = 0) ∧
        ∀ i : Fin (n + 1), op π 1 (singleSubSingle i.castSucc i.succ (1 : ℂ)) z =
          (w.1 i : ℂ) • z := by
  have : FiniteDimensional ℂ S := Module.Finite.iff_fg.2 hS
  let R : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ S := LieHom.restrictEnd (constRep π) hst
  have := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨u, -, hu0, hr, c, d, hcd⟩ := exists_raised_weight
    (A := R.comp (LieHom.fst ℂ (sl (Fin (n + 2)) ℂ) (sl (Fin (n + 2)) ℂ)))
    (S := (⊤ : Submodule ℂ S))
    bot_ne_top.symm (fun _ _ _ _ _ _ => ⟨Submodule.mem_top, Submodule.mem_top⟩)
    fun _ _ _ _ _ _ => Submodule.mem_top
  have hraised := fun a b h hab => (mem_raised.1 hr a b h hab).1
  have hc := fun i => (hcd i).1
  have hu0' : u.1 ≠ 0 := fun h => hu0 (Subtype.ext h)
  have hup : ∀ (a b : Fin (n + 2)) (h : a ≠ b), a < b →
      op π 1 (single a b h (1 : ℂ)) u.1 = 0 := fun a b h hab =>
    congrArg Subtype.val (hraised a b h hab)
  have hwt : ∀ i : Fin (n + 1), op π 1 (singleSubSingle i.castSucc i.succ (1 : ℂ)) u.1 =
      (c i : ℂ) • u.1 := fun i => congrArg Subtype.val (hc i)
  -- the level
  have hsum : ∑ i, c i ≤ K := by
    have hdiag : op π 1 (singleSubSingle (Fin.last (n + 1)) 0 (1 : ℂ)) u.1 =
        (-∑ i, (c i : ℂ)) • u.1 := by
      rw [(isHighestVector_of_highestWeight π (fun f x hf => hkill _ u.2 f
        (fun k hk => hf k (by omega)) x) hup hwt).op_eq (f := 1)
        (fun k hk => by simp [HahnSeries.coeff_one, hk.ne])
        (mem_upperTriangular.2 fun i j hij => singleSubSingle_mem_diagonalPart _ _ i j hij.ne')]
      rw [weightForm, diagonalForm_singleSubSingle]
      congr 1
      simp [HahnSeries.coeff_one, show ∀ j : Fin (n + 1), ¬(n + 1 ≤ (j : ℕ)) from
        fun j => by omega]
    have hij : Fin.last (n + 1) ≠ 0 := Fin.last_pos.ne'
    obtain ⟨q, hq⟩ := exists_natCast_of_pow_apply_eq_zero π.toLieHom
      (e := rootLoop _ _ _ _ hij 1) (f := rootLoop _ _ _ _ hij.symm (-1))
      (m := (K : ℂ) - ∑ i, (c i : ℂ)) (by
        rw [rootLoop_lie_rootLoop_symm (fun _ _ => rfl) hij, add_lie, smul_lie, center_lie,
          smul_zero, add_zero, corootLoop_lie_rootLoop_symm (fun _ _ => rfl) hij]
        norm_num) hu0'
      (hkill _ u.2 _ (VanishesBelow.single 1 1) _) (by
        rw [rootLoop_lie_rootLoop_symm (fun _ _ => rfl) hij, map_add, map_smul, π.map_center,
          LinearMap.add_apply, show (1 : ℤ) + -1 = 0 from rfl, corootLoop,
          HahnSeries.single_zero_one]
        rw [show π.toLieHom (loop _ _ (1 ⊗ₜ singleSubSingle (Fin.last (n + 1)) 0 (1 : ℂ))) u.1 = _
          from hdiag]
        simp only [if_true, Int.cast_one, LinearMap.smul_apply, Module.End.one_apply, one_smul,
          ← add_smul]
        congr 1
        ring) (hnil _ _ _ (-1) _)
    have : ((∑ i, c i : ℕ) : ℂ) + q = K := by push_cast; rw [← hq]; ring
    have : (∑ i, c i) + q = K := by exact_mod_cast this
    omega
  let w : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K} := ⟨fun i => (c i : ℤ),
    (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
      ⟨fun i => by positivity, by exact_mod_cast hsum⟩⟩
  obtain ⟨-, hv, hpos, hupv, hH, hS⟩ := isIntegrableHighestWeight_slRep hN w
  obtain ⟨G, hGv, hG⟩ := exists_hom_of_integrable (fun _ _ => rfl) (fun i => (c i : ℂ))
    (ρ := slRep hN w) hv (fun f x hf => hpos f hf x) (fun i j _ h => hupv i j h)
    (fun i => (hH i).trans (by simp [w])) (slRep_eq_top_of_mem hN w)
    (slRep_rootLoop_pow_apply_eq_zero hN w) π
    (fun f x hf => hkill _ u.2 f (fun k hk => hf k (by omega)) x) hup hwt
    (fun i => hnil _ _ _ 0 _) (hnil _ _ _ (-1) _)
  have hT0 : LinearMap.range G ⊓ S ≠ ⊥ := fun h0 =>
    hu0' ((Submodule.mem_bot ℂ).1 (h0.le ⟨⟨_, hGv⟩, u.2⟩))
  refine ⟨w, G, hG, ((hirr (LinearMap.range G ⊓ S) inf_le_right fun x v ⟨⟨m, hm⟩, hv⟩ =>
      ⟨⟨op (slRep hN w) 1 x m, by rw [hG, hm, constRep_apply]⟩, hst x v hv⟩).resolve_left
        hT0).ge.trans inf_le_left, u.1, u.2, hu0', hup, fun i => ?_⟩
  rw [hwt]
  simp [w]

/-- **An integrable module below a top vector.** A form not killing a vector killed by the loops
vanishing at zero is not killed on some integrable module mapped equivariantly into the given
one. -/
theorem exists_hom_of_kill
    (hnil : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : M),
      ∃ k, (π.toLieHom (rootLoop _ _ i j h m) ^ k) w = 0)
    {z : M} (hz : ∀ f, VanishesBelow 1 f → ∀ x, op π f x z = 0)
    {W : Type*} [AddCommGroup W] [Module ℂ W] {F : M →ₗ[ℂ] W} (hF : F z ≠ 0) :
    ∃ (w : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) (G : slModule hN w →ₗ[ℂ] M),
      (∀ f x m, G (op (slRep hN w) f x m) = op π f x (G m)) ∧ F ∘ₗ G ≠ 0 := by
  obtain ⟨V, hV, hzV, hstab, hkill⟩ := exists_finite_stable_killed π hnil hz
  obtain ⟨S, hSV, hst, hirr, u, hu, hFu⟩ := exists_irreducible_not_killed π hV hstab ⟨z, hzV, hF⟩
  have : FiniteDimensional ℂ V := Module.Finite.iff_fg.2 hV
  obtain ⟨w, G, hG, hSG, -⟩ := exists_hom_of_irreducible hN π hnil
    (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le hSV))
    (fun h => hFu (by rw [(Submodule.eq_bot_iff S).1 h u hu, map_zero])) hst hirr
    fun v hv => hkill v (hSV hv)
  obtain ⟨m, hm⟩ := hSG hu
  exact ⟨w, G, hG, fun h => hFu (by rw [← hm, ← LinearMap.comp_apply, h, LinearMap.zero_apply])⟩

end FarTopology.ConformalBlocks

end
