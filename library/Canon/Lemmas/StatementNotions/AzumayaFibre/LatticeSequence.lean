/-
The exact sequence of a lattice with an action of the De Concini–Kac form.
-/
import Canon.Lemmas.QuantumGroup.DCK.Triangular
import Canon.Lemmas.StatementNotions.AzumayaFibre.FirstOrder
import Canon.Lemmas.StatementNotions.AzumayaFibre.FormAction
import Canon.Lemmas.StatementNotions.AzumayaFibre.Sequence
import Canon.Lemmas.StatementNotions.AzumayaFibre.SmallQuotient
import Canon.Lemmas.StatementNotions.AzumayaFibre.WeylLattice

/-!
# The exact sequence of a lattice and its derivation

A lattice that reduces to the pull-back `F` of a classical representation gives an exact sequence
`0 → F → V' → V → F`.  The action of the De Concini–Kac form on the lattice gives a derivation of
the quantum group at `q` with values in the linear maps from `F` to `V'`, and its values at elements
with a first order part come from this part.

## Main results

* `StatementNotions.AzumayaFibre.nonempty_formLattice`: irreducible representations have lattices.
* `StatementNotions.AzumayaFibre.FormLattice.exists_linear_sequence`: the exact sequence with the
  derivation.
-/

open CategoryTheory QuantumGroup StatementNotions.SmallHopf
open ChainFactorization.IsFrobeniusMap (pullFree)

noncomputable section

namespace StatementNotions.AzumayaFibre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- Every value is taken at `q`. -/
theorem evalAt_surjective :
    Function.Surjective (evalAt ℂ (q : ℂ) : regularAt ℂ (q : ℂ) →+* ℂ) := fun c =>
  ⟨algebraMap ℂ _ c, AlgHom.commutes (evalAt ℂ (q : ℂ)) c⟩

/-- The functions that vanish at `q` are the multiples of `v - q`. -/
theorem evalAt_eq_zero_iff (s : regularAt ℂ (q : ℂ)) :
    evalAt ℂ (q : ℂ) s = 0 ↔ parameterSub q ∣ s := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := Uq.exists_eq_paramSub_mul h
    exact ⟨t, Subtype.ext ht⟩
  · rintro ⟨t, rfl⟩
    rw [map_mul, evalAt_parameterSub, zero_mul]

/-- The pull-back of an irreducible representation is the reduction of a lattice with an action of
the De Concini–Kac form. -/
theorem nonempty_formLattice (hq : G.IsFrobeniusOrder q) (L : ClassicalRep G ℂ)
    [Module.Finite ℂ L.V] (hL : Hopf.IsIrreducibleRep L.ρ) : Nonempty (FormLattice hq L) := by
  obtain ⟨X, p, hX, hX', hp⟩ := exists_isReduction hq (evalAt_surjective (q := q))
    (Uq.eval_regularAtParameter q) L hL
  obtain ⟨σ, h1, h2, h3, h4⟩ := exists_formAction X
  exact ⟨⟨X, hX, hX', σ, h1, h2, h3, h4, p, hp⟩⟩

namespace FormLattice

variable {hq : G.IsFrobeniusOrder q} {L : ClassicalRep G ℂ} [Module.Finite ℂ L.V]
  (T : FormLattice hq L)

/-- A relation between the lattice and an object over `ℂ` that is compatible with Lusztig's form is
compatible with the De Concini–Kac form. -/
theorem rel_act {V : FreeLusztigRep G ℂ q} {R : T.X.V → V.obj.V → Prop}
    (hadd : ∀ x x' v v', R x v → R x' v' → R (x + x') (v + v'))
    (hsmul : ∀ (s : regularAt ℂ (q : ℂ)) x v, R x v → R (s • x) (evalAt ℂ (q : ℂ) s • v))
    (hρ : ∀ (a : Uq.lusztigForm ℤ ℚ G.latticeDatum) x v, R x v →
      R (T.X.ρ (RestrictedUq.ofLusztigForm G.latticeDatum _ _ a) x)
        (V.obj.ρ (RestrictedUq.ofLusztigForm G.latticeDatum ℂ q a) v))
    (u : Uq.dckLocalForm ℂ G.cartan q) (x : T.X.V) (v : V.obj.V) (h : R x v) :
    R (T.act u x) (rep V (specToSmallHopf G q (Uq.dckLocalMk ℂ G.cartan q u)) v) := by
  induction u using dckLocalForm_induction generalizing x v with
  | hs s =>
    rw [T.act_smul, map_one, Uq.dckLocalMk_localSMul, map_one, map_smul, map_one, map_smul, map_one]
    exact hsmul s x v h
  | hE i =>
    rw [T.act_E, Uq.dckLocalMk_localE, specToSmallHopf_E]
    exact hρ ⟨_, Uq.dividedPower_E_mem_lusztigForm i 1⟩ x v h
  | hF i =>
    rw [T.act_F, Uq.dckLocalMk_localF, specToSmallHopf_F]
    exact hρ ⟨_, Uq.dividedPower_F_mem_lusztigForm i 1⟩ x v h
  | hK μ =>
    rw [T.act_K, Uq.dckLocalMk_localK, specToSmallHopf_K]
    exact hρ ⟨_, Uq.K_mem_lusztigForm _⟩ x v h
  | hadd u u' hu hu' =>
    rw [map_add, map_add, map_add, map_add]
    exact hadd _ _ _ _ (hu x v h) (hu' x v h)
  | hmul u u' hu hu' =>
    rw [map_mul, map_mul, map_mul, map_mul]
    exact hu _ _ (hu' x v h)

/-- **The exact sequence of a lattice with its first order parts.** -/
theorem exists_linear_sequence : ∃ (V' V : FreeLusztigRep G ℂ q) (β : pullFree hq L ⟶ V')
    (α : V' ⟶ V) (γ : V ⟶ pullFree hq L) (s : L.V →ₗ[ℂ] V.obj.V)
    (d : Uq.deConciniKacSpecialization ℂ G.cartan q →ₗ[ℂ] L.V →ₗ[ℂ] V'.obj.V),
    Function.Injective β.hom.1 ∧ Function.Exact β.hom.1 α.hom.1 ∧
    Function.Exact α.hom.1 γ.hom.1 ∧ (∀ v, γ.hom.1 (s v) = v) ∧
    (∀ x y, d (x * y) = rep V' (specToSmallHopf G q x) ∘ₗ d y +
      Uq.counitSpec ℂ G.cartan q y • d x) ∧
    (∀ x, α.hom.1 ∘ₗ d x = rep V (specToSmallHopf G q x) ∘ₗ s -
      Uq.counitSpec ℂ G.cartan q x • s) ∧
    ∀ u t, T.IsFirstOrder u t →
      ∀ v, d (Uq.dckLocalMk ℂ G.cartan q u) v = β.hom.1 (t v) := by
  have := T.finite
  obtain ⟨V', V, β, α, γ, a, a', hβ, hβα, hαγ, hγ, hα, hβa, ha, ha'⟩ :=
    exists_sequence (F := pullFree hq L) (evalAt_surjective (q := q)) (Uq.eval_regularAtParameter q)
      evalAt_eq_zero_iff (X := T.X) (fun x h => T.eq_of_smul_eq (h.trans (smul_zero _).symm))
      T.isReduction
  have hact (u x) : a (T.act u x) =
      rep V (specToSmallHopf G q (Uq.dckLocalMk ℂ G.cartan q u)) (a x) :=
    T.rel_act (R := fun x v => a x = v) (fun x x' v v' h h' => by rw [map_add, h, h'])
      (fun s x v h => by rw [map_smulₛₗ, h]; rfl) (fun b x v h => by rw [ha, h]) u x _ rfl
  have hact' (u) (x : LinearMap.ker T.red) : ∃ h : T.act u x ∈ LinearMap.ker T.red,
      a' ⟨T.act u x, h⟩ =
        rep V' (specToSmallHopf G q (Uq.dckLocalMk ℂ G.cartan q u)) (a' x) := by
    refine T.rel_act (R := fun x v => ∃ h : x ∈ LinearMap.ker T.red, a' ⟨x, h⟩ = v) ?_ ?_ ?_ u x _
      ⟨x.2, rfl⟩
    · rintro x x' _ _ ⟨h, rfl⟩ ⟨h', rfl⟩
      exact ⟨add_mem h h', map_add a' ⟨x, h⟩ ⟨x', h'⟩⟩
    · rintro s x _ ⟨h, rfl⟩
      exact ⟨Submodule.smul_mem _ s h, map_smulₛₗ a' s ⟨x, h⟩⟩
    · rintro b x _ ⟨h, rfl⟩
      have hb : T.X.ρ (RestrictedUq.ofLusztigForm G.latticeDatum _ _ b) x ∈ LinearMap.ker T.red :=
        (T.isReduction.map_rho b x).trans ((congrArg _ (LinearMap.mem_ker.1 h)).trans (map_zero _))
      exact ⟨hb, ha' b ⟨x, h⟩ ⟨_, hb⟩ rfl⟩
  have hker (u x) : T.act u x - formCounit u • x ∈ LinearMap.ker T.red := by
    rw [LinearMap.mem_ker, map_sub, T.red_act, T.red_smul, evalAt_formCounit, sub_self]
  -- the coordinates of the derivation
  let D (u : Uq.dckLocalForm ℂ G.cartan q) (x : T.X.V) : V'.obj.V := a' ⟨_, hker u x⟩
  have hD (u x) (y : T.X.V) (hy : y ∈ LinearMap.ker T.red)
      (h : T.act u x - formCounit u • x = y) : D u x = a' ⟨y, hy⟩ := by
    subst h; rfl
  have hDadd (u u' x) : D (u + u') x = D u x + D u' x := by
    rw [← map_add]
    refine hD _ _ _ _ ?_
    change _ = (T.act u x - formCounit u • x) + (T.act u' x - formCounit u' • x)
    rw [map_add, LinearMap.add_apply, formCounit_add, add_smul]
    abel
  have hDsmul (s u x) : D (Uq.localSMul s u) x = evalAt ℂ (q : ℂ) s • D u x := by
    refine Eq.trans (hD _ _ _ (Submodule.smul_mem _ s (hker u x)) ?_)
      (map_smulₛₗ a' s ⟨_, hker u x⟩)
    rw [T.act_smul, formCounit_localSMul, smul_sub, mul_smul, LinearMap.smul_apply]
  have hDeq (u u' x) (h : Uq.dckLocalMk ℂ G.cartan q u = Uq.dckLocalMk ℂ G.cartan q u') :
      D u x = D u' x := by
    obtain ⟨w, hw, hu⟩ := Uq.exists_eq_smul_of_dckLocalMk_eq_zero (x := u - u')
      (by rw [map_sub, h, sub_self])
    have hu' : u = Uq.localSMul (parameterSub q) ⟨w, hw⟩ + u' :=
      sub_eq_iff_eq_add.1 (Subtype.ext hu)
    rw [hu', hDadd, hDsmul, evalAt_parameterSub, zero_smul, zero_add]
  have hmk := Uq.dckLocalMk_surjective (k := ℂ) (C := G.cartan) (ζ := q)
  let b := Module.Free.chooseBasis ℂ L.V
  choose x hx using fun i => T.isReduction.surjective (b i)
  let s : L.V →ₗ[ℂ] V.obj.V := b.constr ℂ fun i => a (x i)
  let d : Uq.deConciniKacSpecialization ℂ G.cartan q →ₗ[ℂ] L.V →ₗ[ℂ] V'.obj.V :=
    { toFun z := b.constr ℂ fun i => D (hmk z).choose (x i)
      map_add' z z' := b.ext fun i => by
        rw [LinearMap.add_apply, b.constr_basis, b.constr_basis, b.constr_basis, ← hDadd]
        refine hDeq _ _ _ ?_
        rw [map_add, (hmk z).choose_spec, (hmk z').choose_spec, (hmk (z + z')).choose_spec]
      map_smul' c z := b.ext fun i => by
        rw [LinearMap.smul_apply, b.constr_basis, b.constr_basis]
        refine (hDeq _ (Uq.localSMul (algebraMap ℂ _ c) (hmk z).choose) _ ?_).trans ?_
        · rw [Uq.dckLocalMk_localSMul, AlgHom.commutes, (hmk z).choose_spec,
            (hmk (c • z)).choose_spec]
          rfl
        · rw [hDsmul, AlgHom.commutes]
          rfl }
  have hs (i) : s (b i) = a (x i) := b.constr_basis ..
  have hd (u i) : d (Uq.dckLocalMk ℂ G.cartan q u) (b i) = D u (x i) :=
    (b.constr_basis ℂ _ i).trans (hDeq _ _ _ (hmk _).choose_spec)
  refine ⟨V', V, β, α, γ, s, d, hβ, hβα, hαγ, fun v => ?_, fun y z => ?_, fun y => ?_,
    fun u t ht v => ?_⟩
  · have h : γ.hom.1 ∘ₗ s = LinearMap.id := b.ext fun i =>
      (congrArg γ.hom.1 (hs i)).trans ((hγ _).trans (hx i))
    exact LinearMap.congr_fun h v
  · obtain ⟨u, rfl⟩ := hmk y
    obtain ⟨u', rfl⟩ := hmk z
    refine b.ext fun i => ?_
    obtain ⟨h, e : a' ⟨_, h⟩ = rep V' _ (D u' (x i))⟩ := hact' u ⟨_, hker u' (x i)⟩
    rw [← map_mul, hd, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, hd, hd, ← e,
      Uq.counitSpec_mk, ← evalAt_formCounit]
    refine (hD _ _ _ (add_mem h (Submodule.smul_mem _ (formCounit u') (hker u (x i)))) ?_).trans
      ((map_add a' ⟨_, h⟩ ⟨_, Submodule.smul_mem _ _ (hker u (x i))⟩).trans
        (congrArg _ (map_smulₛₗ a' (formCounit u') ⟨_, hker u (x i)⟩)))
    rw [map_mul, Module.End.mul_apply, formCounit_mul, map_sub, map_smul, smul_sub, mul_comm,
      mul_smul]
    abel
  · obtain ⟨u, rfl⟩ := hmk y
    refine b.ext fun i => ?_
    rw [LinearMap.comp_apply, hd, hα, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, hs, ← hact, Uq.counitSpec_mk, ← evalAt_formCounit]
    refine (map_sub a _ _).trans (congrArg _ (map_smulₛₗ a _ _))
  · have h : d (Uq.dckLocalMk ℂ G.cartan q u) = β.hom.1 ∘ₗ t := b.ext fun i => by
      obtain ⟨y, hy, hyt⟩ := ht (x i)
      exact (hd u i).trans ((hβa y ⟨_, hker u (x i)⟩ hy).symm.trans
        (congrArg β.hom.1 (hyt.trans (congrArg t (hx i)))))
    exact LinearMap.congr_fun h v

end FormLattice

end StatementNotions.AzumayaFibre

end
