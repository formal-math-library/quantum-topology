import Canon.Models.QuantumSl2.LusztigLattice


noncomputable section
open FreeAlgebra QuantumGroup

namespace UqSl2
universe u
variable {k : Type u} [Field k]

section Sim

def ratRep : Uvrat k sl2Cartan sl2Sym →ₐ[RatFunc k]
    Module.End (RatFunc k) (PBWModule (RatFunc k)) :=
  (pbwRep (ratParam_sq_ne_one (k := k))).comp (ofUqAt (ratParam k))

theorem ratRep_gen (g : QuantumGroup.Gen (Fin 1)) :
    ratRep (UqAt.gen sl2Cartan sl2Sym (ratParam k) g) = opGen (ratParam k) (ofLGen g) := by
  simp [ratRep, ofUqAt_gen, pbwRep_gen]

variable {q : kˣ} (hq : (q : k) ^ 2 ≠ 1)

def simSet : Set (Uvrat k sl2Cartan sl2Sym × U q) :=
  {p | ∀ l : Lat q, ∃ m : Lat q, ratRep p.1 (latIncl q l) = latIncl q m ∧
    pbwRep hq p.2 (latRed q l) = latRed q m}

theorem one_mem_simSet : (1 : Uvrat k sl2Cartan sl2Sym × U q) ∈ simSet hq :=
  fun l => ⟨l, by simp, by simp⟩

theorem mul_mem_simSet {a b : Uvrat k sl2Cartan sl2Sym × U q} (ha : a ∈ simSet hq)
    (hb : b ∈ simSet hq) : a * b ∈ simSet hq := by
  intro l
  obtain ⟨m, h1, h1'⟩ := hb l
  obtain ⟨m', h2, h2'⟩ := ha m
  exact ⟨m', by simp [h1, h2], by simp [h1', h2']⟩

theorem add_mem_simSet {a b : Uvrat k sl2Cartan sl2Sym × U q} (ha : a ∈ simSet hq)
    (hb : b ∈ simSet hq) : a + b ∈ simSet hq := by
  intro l
  obtain ⟨m, h1, h1'⟩ := ha l
  obtain ⟨m', h2, h2'⟩ := hb l
  exact ⟨m + m', by simp [h1, h2], by simp [h1', h2']⟩

theorem scalar_mem_simSet (o : regularAt k (q : k)) {a : Uvrat k sl2Cartan sl2Sym × U q}
    (ha : a ∈ simSet hq) :
    (algebraMap (RatFunc k) _ (o : RatFunc k) * a.1,
      algebraMap k (U q) (evalAt k (q : k) o) * a.2) ∈ simSet hq := by
  intro l
  obtain ⟨m, h1, h1'⟩ := ha l
  refine ⟨o • m, ?_, ?_⟩
  · simp [h1, Subalgebra.smul_def]
  · simp [h1', latRed_smul]

def simAlg : Subalgebra k (Uvrat k sl2Cartan sl2Sym × U q) where
  carrier := simSet hq
  mul_mem' := mul_mem_simSet hq
  add_mem' := add_mem_simSet hq
  algebraMap_mem' c := by
    have h := scalar_mem_simSet hq (algebraMap k _ c) (one_mem_simSet hq)
    simpa [Prod.algebraMap_apply, IsScalarTower.algebraMap_apply k (RatFunc k)] using h

theorem gen_mem_simAlg (g : QuantumGroup.Gen (Fin 1)) :
    (UqAt.gen sl2Cartan sl2Sym (ratParam k) g, gen (ofLGen g)) ∈ simAlg hq := by
  intro l
  exact ⟨latGen hq (ofLGen g) l, by rw [ratRep_gen, latIncl_latGen],
    by rw [pbwRep_gen, latRed_latGen]⟩

theorem pbwEval_injective : Function.Injective (pbwEval hq) := by
  intro y y' h
  obtain ⟨v, rfl⟩ := pbwMap_surjective hq y
  obtain ⟨v', rfl⟩ := pbwMap_surjective hq y'
  rw [pbwEval_pbwMap, pbwEval_pbwMap] at h
  rw [h]

theorem simAlg_unique {x : Uvrat k sl2Cartan sl2Sym} {y y' : U q} (h : (x, y) ∈ simAlg hq)
    (h' : (x, y') ∈ simAlg hq) : y = y' := by
  obtain ⟨m, h1, h1'⟩ := h (Finsupp.single (0, 0, 0) 1)
  obtain ⟨m', h2, h2'⟩ := h' (Finsupp.single (0, 0, 0) 1)
  obtain rfl : m = m' := latIncl_injective (h1.symm.trans h2)
  apply pbwEval_injective hq
  simp only [latRed_single, map_one] at h1' h2'
  simp [pbwEval, h1', h2']

end Sim

theorem map_balancedFactorial {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (v : Rˣ)
    (n : ℕ) : φ (balancedFactorial v n) = balancedFactorial (Units.map φ.toMonoidHom v) n := by
  have h (m : ℤ) : φ ((v ^ m : Rˣ) : R) = ((Units.map φ.toMonoidHom v ^ m : Sˣ) : S) := by
    rw [← map_zpow]; rfl
  simp [balancedFactorial, balancedInt, map_prod, map_sum, h]

section Form
variable {q : kˣ} (hq : (q : k) ^ 2 ≠ 1)

theorem ev_bfO (n : ℕ) :
    evalAt k (q : k) (balancedFactorial (vO q) n) = balancedFactorial q n := by
  rw [← AlgHom.coe_toRingHom, map_balancedFactorial]
  congr 1
  exact map_vO_ev q

theorem val_bfO (n : ℕ) :
    ((balancedFactorial (vO q) n : regularAt k (q : k)) : RatFunc k) =
      balancedFactorial (ratParam k) n := by
  rw [← Subalgebra.coe_val, ← AlgHom.coe_toRingHom, map_balancedFactorial]
  congr 1

def bfUnit (hfac : ∀ n, balancedFactorial q n ≠ 0) (n : ℕ) : (regularAt k (q : k))ˣ :=
  regUnit q (balancedFactorial (vO q) n) (by rw [ev_bfO]; exact hfac n)

def lTarget (q : kˣ) : QuantumGroup.Gen (Fin 1) → ℕ → U q
  | .E _, n => (balancedFactorial q n)⁻¹ • gen .E ^ n
  | .F _, n => (balancedFactorial q n)⁻¹ • gen .F ^ n
  | .K _, n => gen .K ^ n
  | .Kinv _, n => gen .Kinv ^ n

theorem divided_mem_simAlg (hfac : ∀ n, balancedFactorial q n ≠ 0)
    (g : QuantumGroup.Gen (Fin 1)) (n : ℕ) :
    (Uvrat.dividedPower k sl2Cartan sl2Sym g n, lTarget q g n) ∈ simAlg hq := by
  have hpow := pow_mem (gen_mem_simAlg hq g) n
  have hs := scalar_mem_simSet hq (((bfUnit hfac n)⁻¹ : (regularAt k (q : k))ˣ) :
    regularAt k (q : k)) hpow
  have hv : ((((bfUnit hfac n)⁻¹ : (regularAt k (q : k))ˣ) : regularAt k (q : k)) :
      RatFunc k) = (balancedFactorial (ratParam k) n)⁻¹ := by
    rw [← val_bfO]; rfl
  have he : evalAt k (q : k) (((bfUnit hfac n)⁻¹ : (regularAt k (q : k))ˣ) :
      regularAt k (q : k)) = (balancedFactorial q n)⁻¹ := by
    rw [← ev_bfO]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul]
    exact (congrArg (evalAt k (q : k)) (Units.inv_mul (bfUnit hfac n))).trans (map_one _)
  rw [hv, he] at hs
  rcases g with i | i | i | i
  · change _ ∈ simSet hq
    simpa [Uvrat.dividedPower, lTarget, ofLGen, Algebra.smul_def] using hs
  · change _ ∈ simSet hq
    simpa [Uvrat.dividedPower, lTarget, ofLGen, Algebra.smul_def] using hs
  · simpa [Uvrat.dividedPower, lTarget, ofLGen] using hpow
  · simpa [Uvrat.dividedPower, lTarget, ofLGen] using hpow

def simFst : simAlg hq →ₐ[k] Uvrat k sl2Cartan sl2Sym :=
  (AlgHom.fst k _ _).comp (simAlg hq).val

theorem simFst_injective : Function.Injective (simFst hq) := by
  intro a b h
  have hb : ((a : Uvrat k sl2Cartan sl2Sym × U q).1, (b : Uvrat k sl2Cartan sl2Sym × U q).2) ∈
      simAlg hq := by
    rw [show (a : Uvrat k sl2Cartan sl2Sym × U q).1 = (b : Uvrat k sl2Cartan sl2Sym × U q).1
      from h]
    exact b.2
  exact Subtype.ext (Prod.ext h (simAlg_unique hq a.2 hb))

theorem scalar_mem_simAlg (o : regularAt k (q : k)) :
    (algebraMap (RatFunc k) (Uvrat k sl2Cartan sl2Sym) (o : RatFunc k),
      algebraMap k (U q) (evalAt k (q : k) o)) ∈ simAlg hq := by
  change _ ∈ simSet hq
  simpa using scalar_mem_simSet hq o (one_mem_simSet hq)

theorem lusztigForm_le (hfac : ∀ n, balancedFactorial q n ≠ 0) :
    QuantumGroup.lusztigForm k sl2Cartan sl2Sym ≤ (simFst hq).range := by
  refine Algebra.adjoin_le ?_
  rintro x ((rfl | rfl) | ⟨⟨g, n⟩, rfl⟩)
  · exact ⟨⟨_, scalar_mem_simAlg hq ⟨RatFunc.X, X_mem_regularAt q⟩⟩, rfl⟩
  · exact ⟨⟨_, scalar_mem_simAlg hq (((vO q)⁻¹ : (regularAt k (q : k))ˣ) :
      regularAt k (q : k))⟩, rfl⟩
  · exact ⟨⟨_, divided_mem_simAlg hq hfac g n⟩, rfl⟩

def formToU (hfac : ∀ n, balancedFactorial q n ≠ 0) :
    QuantumGroup.lusztigForm k sl2Cartan sl2Sym →ₐ[k] U q :=
  ((AlgHom.snd k _ _).comp (simAlg hq).val).comp
    ((AlgEquiv.ofInjective (simFst hq) (simFst_injective hq)).symm.toAlgHom.comp
      (Subalgebra.inclusion (lusztigForm_le hq hfac)))

theorem formToU_spec (hfac : ∀ n, balancedFactorial q n ≠ 0)
    {x : QuantumGroup.lusztigForm k sl2Cartan sl2Sym} {y : U q}
    (h : ((x : Uvrat k sl2Cartan sl2Sym), y) ∈ simAlg hq) : formToU hq hfac x = y := by
  set e := AlgEquiv.ofInjective (simFst hq) (simFst_injective hq)
  set s := e.symm (Subalgebra.inclusion (lusztigForm_le hq hfac) x)
  have hs : simFst hq s = x :=
    congrArg Subtype.val (e.apply_symm_apply (Subalgebra.inclusion (lusztigForm_le hq hfac) x))
  have hmem : ((x : Uvrat k sl2Cartan sl2Sym), (s : Uvrat k sl2Cartan sl2Sym × U q).2) ∈
      simAlg hq := by
    rw [← hs]; exact s.2
  exact simAlg_unique hq hmem h

theorem formToU_gen (hfac : ∀ n, balancedFactorial q n ≠ 0) (g : QuantumGroup.Gen (Fin 1)) (n : ℕ) :
    formToU hq hfac (lusztigGen k sl2Cartan sl2Sym g n) = lTarget q g n :=
  formToU_spec hq hfac (divided_mem_simAlg hq hfac g n)

theorem formToU_param (hfac : ∀ n, balancedFactorial q n ≠ 0) :
    formToU hq hfac (lusztigParam k sl2Cartan sl2Sym) = algebraMap k _ (q : k) := by
  apply formToU_spec
  have h := scalar_mem_simAlg hq ⟨RatFunc.X, X_mem_regularAt q⟩
  rw [evalAt_X] at h
  exact h

def lusztigToU (hfac : ∀ n, balancedFactorial q n ≠ 0) : LusztigAt k sl2Cartan sl2Sym q →ₐ[k] U q :=
  RingQuot.liftAlgHom k ⟨formToU hq hfac, fun a b ⟨ha, hb⟩ => by
    obtain rfl : a = lusztigParam k sl2Cartan sl2Sym := Subtype.ext ha
    obtain rfl : b = algebraMap k _ (q : k) := Subtype.ext hb
    rw [formToU_param, AlgHom.commutes]⟩

theorem lusztigToU_gen (hfac : ∀ n, balancedFactorial q n ≠ 0)
    (g : QuantumGroup.Gen (Fin 1)) (n : ℕ) :
    lusztigToU hq hfac (LusztigAt.gen k sl2Cartan sl2Sym q g n) = lTarget q g n := by
  rw [lusztigToU, LusztigAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact formToU_gen hq hfac g n

end Form

end UqSl2
