/-
Homomorphisms between the lattices of two orders, and the twisted cocentres of the orders.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Canon.Lemmas.StatementNotions.GenusOne.SemilinearHom
import Canon.Lemmas.StatementNotions.GenusOne.TwoOrders
import Mathlib.RingTheory.Localization.FractionRing

/-!
# From lattices to the twisted cocentres of two orders

Two orders `A` and `B` over a regular ring `R` act on lattices `Q` and `N` in vector spaces over a
field `L`.  The `L`-linear maps that bring `Q` into `N`, multiplied by a power of an ideal, are a
bimodule over the two orders.  Automorphisms of the lattices over a flat extension of `R` that are
semilinear for automorphisms of the orders give one of this bimodule.

## Main results

* `StatementNotions.GenusOne.exists_retract_of_homLattice`: the twisted cocentre of `S ⊗ A` is a
  direct summand of the one of `S ⊗ B`, up to a factor.
-/

universe u

open CategoryTheory Abelian MulOpposite Module
open scoped TensorProduct

namespace StatementNotions.GenusOne

/-- A map on a lattice that is linear over a ring extends to the vector space over its fractions. -/
private theorem exists_linearMap_lattice {H L Q V W : Type*} [CommRing H] [Field L] [Algebra H L]
    [IsFractionRing H L] [AddCommGroup Q] [Module H Q] [AddCommGroup V] [Module L V]
    [AddCommGroup W] [Module L W] (i : Q →+ V) (hi : Function.Injective i)
    (hiV : Submodule.span L (Set.range i) = ⊤)
    (hiH : ∀ (c : H) q, i (c • q) = algebraMap H L c • i q) (f : Q →+ W)
    (hf : ∀ (c : H) q, f (c • q) = algebraMap H L c • f q) :
    ∃ φ : V →ₗ[L] W, ∀ q, φ (i q) = f q := by
  let j : Q →+ V × W := i.prod f
  have hj (c : H) (q : Q) : j (c • q) = algebraMap H L c • j q := Prod.ext (hiH c q) (hf c q)
  let G := Submodule.span L (Set.range j)
  have hG (z : V × W) (hz : z ∈ G) : ∃ (s : H) (q : Q), algebraMap H L s ≠ 0 ∧
      algebraMap H L s • z = j q := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨q, rfl⟩ := hz
      exact ⟨1, q, by simp, by simp⟩
    | zero => exact ⟨1, 0, by simp, by simp⟩
    | add z z' _ _ hz hz' =>
      obtain ⟨s, q, hs, hq⟩ := hz
      obtain ⟨s', q', hs', hq'⟩ := hz'
      refine ⟨s * s', s' • q + s • q', by simp [hs, hs'], ?_⟩
      rw [map_add, hj, hj, ← hq, ← hq', smul_smul, smul_smul, map_mul, smul_add, mul_comm]
    | smul l z _ hz =>
      obtain ⟨s, q, hs, hq⟩ := hz
      obtain ⟨a, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := H) l
      have ht' : algebraMap H L t ≠ 0 := (IsLocalization.map_units L ⟨t, ht⟩).ne_zero
      refine ⟨t * s, a • q, by simp [hs, ht'], ?_⟩
      rw [hj, ← hq, smul_smul, smul_smul, map_mul]
      field_simp
  have hb : Function.Bijective (Prod.fst ∘ G.subtype) := by
    refine ⟨fun z z' h => ?_, fun v => ?_⟩
    · obtain ⟨s, q, hs, hq⟩ := hG _ (G.sub_mem z.2 z'.2)
      have h0 : q = 0 := hi (by
        rw [map_zero]
        exact (congrArg Prod.fst hq).symm.trans
          ((congrArg (algebraMap H L s • ·) (sub_eq_zero.2 h)).trans (smul_zero _)))
      rw [h0, map_zero, smul_eq_zero] at hq
      exact Subtype.ext (sub_eq_zero.1 (hq.resolve_left hs))
    · have h : G.map (LinearMap.fst L V W) = ⊤ := by
        rw [Submodule.map_span, ← Set.range_comp]
        exact hiV
      obtain ⟨z, hz, hv⟩ := Submodule.mem_map.1 (h ▸ Submodule.mem_top : v ∈ _)
      exact ⟨⟨z, hz⟩, hv⟩
  obtain ⟨φ, hφ⟩ := Submodule.exists_eq_graph hb
  exact ⟨φ, fun q => ((φ.mem_graph_iff (x := j q)).1 (hφ ▸ Submodule.subset_span ⟨q, rfl⟩)).symm⟩

section Right

variable {R L V W A B : Type*} [CommRing R] [Field L] [AddCommGroup V] [Module R V] [Module L V]
  [AddCommGroup W] [Module L W] [Ring A] [Module A V] [SMulCommClass L A V] [Ring B] [Module B W]
  [SMulCommClass L B W]

variable (L V) in
/-- The multiplication by an element of an algebra. -/
private def mulLeft (a : A) : End L V where
  toFun v := a • v
  map_add' := smul_add a
  map_smul' l v := (smul_comm l a v).symm

/-- The right action of an algebra on the linear maps that bring one lattice into another. -/
@[reducible]
private def rightModule {Q : Submodule R V} {Z : Submodule B W}
    (hA : ∀ (a : A), ∀ v ∈ Q, a • v ∈ Q) : Module Aᵐᵒᵖ (homLattice L Q Z) where
  smul a φ := ⟨(φ : V →ₗ[L] W) ∘ₗ mulLeft L V (unop a), fun v hv => φ.2 _ (hA _ v hv)⟩
  one_smul φ := Subtype.ext (LinearMap.ext fun v => congrArg φ.1 (one_smul A v))
  mul_smul a b φ := Subtype.ext (LinearMap.ext fun v =>
    congrArg φ.1 (mul_smul (unop b) (unop a) v))
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul a b φ := Subtype.ext (LinearMap.ext fun v =>
    (congrArg φ.1 (add_smul (unop a) (unop b) v)).trans (map_add φ.1 _ _))
  zero_smul φ := Subtype.ext (LinearMap.ext fun v =>
    (congrArg φ.1 (zero_smul A v)).trans (map_zero φ.1))

end Right

/-- **From lattices to the twisted cocentres of two orders.** -/
theorem exists_retract_of_homLattice {R L H V W A B Q N : Type u} [CommRing R] [IsNoetherianRing R]
    [Field L] [Algebra R L] [CommRing H] [Algebra R H] [Module.Finite R H] [Algebra H L]
    [IsScalarTower R H L] [IsFractionRing H L] [AddCommGroup V] [Module R V] [Module L V]
    [IsScalarTower R L V] [AddCommGroup W] [Module R W] [Module L W] [IsScalarTower R L W]
    -- the two orders
    [Ring A] [Algebra R A] [Module.Finite R A] [Projective R A] [Module A V]
    [IsScalarTower R A V] [SMulCommClass L A V] [Ring B] [Algebra R B] [Module.Finite R B]
    [Projective R B] [Module B W] [IsScalarTower R B W] [SMulCommClass L B W]
    (hR : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      ∃ m, HasProjectiveDimensionLT (ModuleCat.of R M) (m + 1))
    (hA : ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
      [Module.Finite R M] [Projective R M], Projective A M)
    (hB : ∀ (M : Type u) [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]
      [Module.Finite R M] [Projective R M], Projective B M)
    -- the two lattices
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module A Q] [IsScalarTower R A Q]
    [Module H Q] [IsScalarTower R H Q] (i : Q →ₗ[R] V) (hi : Function.Injective i)
    (hiV : Submodule.span L (Set.range i) = ⊤) (hiA : ∀ (a : A) q, i (a • q) = a • i q)
    (hiH : ∀ (c : H) q, i (c • q) = algebraMap H L c • i q)
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module B N] [IsScalarTower R B N]
    [Module H N] [IsScalarTower R H N] [SMulCommClass B H N] (i' : N →ₗ[R] W)
    (hi' : Function.Injective i') (hiB : ∀ (b : B) m, i' (b • m) = b • i' m)
    (hiH' : ∀ (c : H) m, i' (c • m) = algebraMap H L c • i' m)
    -- the coordinates `x`, multiplied into `H`
    {ι : Type*} [Nonempty ι] {x : ι → L} (hx : ∀ l, x l ≠ 0) {c : L} (hc : c ≠ 0) {h : ι → H}
    (hh : ∀ l, algebraMap H L (h l) = c * x l) {n : ℕ} {Z : Submodule B W}
    (hZ : ∀ w, w ∈ Z ↔ ∃ m ∈ Ideal.span (Set.range h) ^ n • (⊤ : Submodule H N), i' m = c ^ n • w)
    -- the bimodule of homomorphisms and its endomorphisms
    [Module.Finite R (homLattice L (LinearMap.range i) Z)]
    (hY : ∀ l, 0 < l → Subsingleton (Ext (ModuleCat.of B (homLattice L (LinearMap.range i) Z))
      (ModuleCat.of B (homLattice L (LinearMap.range i) Z)) l))
    {E : Set (End L V)} {r : ℕ} {e : Fin r → H}
    (hE : ∀ (a : Fin r → A) (g : End L V),
      (∀ v, g v = ∑ l, algebraMap H L (e l) • a l • v) → g ∈ E)
    (hE' : ∀ g ∈ E, ∃! a : Fin r → A, ∀ v, g v = ∑ l, algebraMap H L (e l) • a l • v)
    (hEY : ∀ g ∈ E, ∀ φ ∈ homLattice L (LinearMap.range i) Z,
      φ ∘ₗ g ∈ homLattice L (LinearMap.range i) Z)
    (hYE : ∀ f : End B (homLattice L (LinearMap.range i) Z), ∃! g : End L V, g ∈ E ∧
      ∀ φ, (f φ : V →ₗ[L] W) = (φ : V →ₗ[L] W) ∘ₗ g)
    -- the flat extension and its automorphisms
    {S : Type u} [CommRing S] [Algebra R S] [Flat R S] (ψ : S ≃+* S) (θ : S ⊗[R] A ≃+* S ⊗[R] A)
    (hθ : ∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1) (η : S ⊗[R] B ≃+* S ⊗[R] B)
    (hη : ∀ s, η (s ⊗ₜ 1) = ψ s ⊗ₜ 1) (κ : S ⊗[R] H ≃+* S ⊗[R] H)
    (σ : Extend R S Q ≃+ Extend R S Q) (hσA : ∀ (a : S ⊗[R] A) q, σ (a • q) = θ a • σ q)
    (hσH : ∀ (c : S ⊗[R] H) q, σ (c • q) = κ c • σ q) (τ : Extend R S N ≃+ Extend R S N)
    (hτB : ∀ (b : S ⊗[R] B) m, τ (b • m) = η b • τ m)
    (hτH : ∀ (c : S ⊗[R] H) m, τ (c • m) = κ c • τ m) {h' : ι → S ⊗[R] H}
    (hs : Ideal.span (Set.range h') = Ideal.span (Set.range fun l => (1 : S) ⊗ₜ[R] h l))
    (hκ : ∀ l l', κ (1 ⊗ₜ h l) * h' l' = κ (1 ⊗ₜ h l') * h' l) {M : Fin r → Fin r → S}
    (hM : ∀ l, κ (1 ⊗ₜ e l) = ∑ l', M l l' ⊗ₜ e l') :
    ∃ (f : (S ⊗[R] A) ⧸ twistedCommutators S (θ : S ⊗[R] A →+* S ⊗[R] A) →ₗ[S]
        (S ⊗[R] B) ⧸ twistedCommutators S (η : S ⊗[R] B →+* S ⊗[R] B))
      (t : (S ⊗[R] B) ⧸ twistedCommutators S (η : S ⊗[R] B →+* S ⊗[R] B) →ₗ[S]
        (S ⊗[R] A) ⧸ twistedCommutators S (θ : S ⊗[R] A →+* S ⊗[R] A)),
      ∀ m, t (f m) = (∑ l, M l l) • m := by
  have hA' : ∀ (a : A), ∀ v ∈ LinearMap.range i, a • v ∈ LinearMap.range i := by
    rintro a _ ⟨q, rfl⟩
    exact ⟨a • q, hiA a q⟩
  let : Module Aᵐᵒᵖ (homLattice L (LinearMap.range i) Z) := rightModule hA'
  have hop (a : A) (φ : homLattice L (LinearMap.range i) Z) (v : V) :
      (op a • φ : homLattice L (LinearMap.range i) Z).1 v = φ.1 (a • v) := rfl
  have : IsScalarTower R Aᵐᵒᵖ (homLattice L (LinearMap.range i) Z) := ⟨fun s a φ =>
    Subtype.ext (LinearMap.ext fun v => (congrArg φ.1 (smul_assoc s (unop a) v)).trans
      (φ.1.map_smul_of_tower s (unop a • v)))⟩
  have : SMulCommClass B Aᵐᵒᵖ (homLattice L (LinearMap.range i) Z) := ⟨fun _ _ _ => rfl⟩
  -- the values
  choose m hm hm' using fun (φ : homLattice L (LinearMap.range i) Z) (q : Q) =>
    (hZ _).1 (φ.2 (i q) ⟨q, rfl⟩)
  let ev : homLattice L (LinearMap.range i) Z →ₗ[R] Q →ₗ[R] N := LinearMap.mk₂ R m
    (fun φ ψ q => hi' (by
      rw [map_add, hm', hm', hm', ← smul_add]; rfl))
    (fun s φ q => hi' (by
      rw [map_smul, hm', hm', smul_comm]; rfl))
    (fun φ q q' => hi' (by
      rw [map_add, hm', hm', hm', ← smul_add, map_add, map_add]))
    (fun s φ q => hi' (by
      rw [map_smul, hm', hm', smul_comm, map_smul, LinearMap.map_smul_of_tower]))
  have hev (φ q) : i' (ev φ q) = c ^ n • φ.1 (i q) := hm' φ q
  have hcn : c ^ n ≠ 0 := pow_ne_zero n hc
  have hevi : Function.Injective ev := fun φ ψ h => Subtype.ext (LinearMap.ext_on hiV (by
    rintro _ ⟨q, rfl⟩
    exact smul_right_injective W hcn ((hev φ q).symm.trans
      ((congrArg (fun f : Q →ₗ[R] N => i' (f q)) h).trans (hev ψ q)))))
  have hevB (b : B) (φ) (q) : ev (b • φ) q = b • ev φ q := hi' (by
    rw [hev, hiB, hev]
    exact smul_comm (c ^ n) b (φ.1 (i q)))
  have hevA (a : A) (φ) (q) : ev (op a • φ) q = ev φ (a • q) := hi' (by
    rw [hev, hev, hop, hiA])
  have hrange (f : Q →ₗ[R] N) : f ∈ LinearMap.range ev ↔ (∀ (c : H) q, f (c • q) = c • f q) ∧
      ∀ q, f q ∈ Ideal.span (Set.range h) ^ n • (⊤ : Submodule H N) := by
    constructor
    · rintro ⟨φ, rfl⟩
      refine ⟨fun a q => hi' ?_, hm φ⟩
      rw [hev, hiH', hev, hiH, map_smul, smul_comm]
    · rintro ⟨hf, hfn⟩
      obtain ⟨φ, hφ⟩ := exists_linearMap_lattice (H := H) i.toAddMonoidHom hi hiV hiH
        ((c ^ n)⁻¹ • i' ∘ₗ f).toAddMonoidHom fun a q => by
          change (c ^ n)⁻¹ • i' (f (a • q)) = algebraMap H L a • (c ^ n)⁻¹ • i' (f q)
          rw [hf, hiH', smul_comm]
      have hφ' (q : Q) : i' (f q) = c ^ n • φ (i q) :=
        (smul_inv_smul₀ hcn (i' (f q))).symm.trans (congrArg (c ^ n • ·) (hφ q).symm)
      refine ⟨⟨φ, ?_⟩, LinearMap.ext fun q => hi' ((hev _ q).trans (hφ' q).symm)⟩
      rintro _ ⟨q, rfl⟩
      exact (hZ _).2 ⟨f q, hfn q, hφ' q⟩
  -- the endomorphisms
  let G (a : Fin r → A) : End L V := ∑ l, algebraMap H L (e l) • mulLeft L V (a l)
  have hG (a : Fin r → A) (v : V) : G a v = ∑ l, algebraMap H L (e l) • a l • v :=
    LinearMap.sum_apply _ _ v
  have hGE (a : Fin r → A) : G a ∈ E := hE a _ (hG a)
  have hG1 (l : Fin r) (v : V) : G (Pi.single l 1) v = algebraMap H L (e l) • v := by
    rw [hG, Finset.sum_eq_single l, Pi.single_eq_same, one_smul]
    · intro l' _ hl
      rw [Pi.single_eq_of_ne hl, zero_smul, smul_zero]
    · simp
  let w (l : Fin r) : homLattice L (LinearMap.range i) Z →ₗ[B] homLattice L (LinearMap.range i) Z :=
    { toFun φ := ⟨φ.1 ∘ₗ G (Pi.single l 1), hEY _ (hGE _) _ φ.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hw (l) (φ) (v : V) : (w l φ).1 v = φ.1 (algebraMap H L (e l) • v) :=
    congrArg φ.1 (hG1 l v)
  have hwop (l) (a : A) (φ) : w l (op a • φ) = op a • w l φ :=
    Subtype.ext (LinearMap.ext fun v => by
      rw [hw, hop, hop, hw, smul_comm (algebraMap H L (e l)) a])
  have hsum (a : Fin r → A) (φ) : (∑ l, op (a l) • w l φ).1 = φ.1 ∘ₗ G a := by
    refine LinearMap.ext fun v => ?_
    rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, LinearMap.comp_apply, hG, map_sum]
    exact Finset.sum_congr rfl fun l _ => (hop _ _ v).trans (hw l φ _)
  have hwY (f : homLattice L (LinearMap.range i) Z →ₗ[B] homLattice L (LinearMap.range i) Z) :
      ∃! a : Fin r → A, ∀ φ, f φ = ∑ l, op (a l) • w l φ := by
    obtain ⟨g, ⟨hg, hfg⟩, hgu⟩ := hYE f
    obtain ⟨a, ha, hau⟩ := hE' g hg
    have hga : g = G a := LinearMap.ext fun v => (ha v).trans (hG a v).symm
    refine ⟨a, fun φ => Subtype.ext ((hfg φ).trans (by rw [hsum, hga])),
      fun b hb => hau b fun v => ?_⟩
    rw [← hgu (G b) ⟨hGE b, fun φ => (congrArg Subtype.val (hb φ)).trans (hsum b φ)⟩, hG]
  have hinj (l : ι) : Function.Injective (LinearMap.lsmul H N (h l)) := fun p p' hp => hi' (by
    have h1 : algebraMap H L (h l) ≠ 0 := hh l ▸ mul_ne_zero hc (hx l)
    exact smul_right_injective W h1 ((hiH' _ p).symm.trans ((congrArg i' hp).trans (hiH' _ p'))))
  have hmul (l : ι) (m : Extend R S N) :
      Extend.map R S (LinearMap.lsmul H N (h l)) m = ((1 : S) ⊗ₜ[R] h l) • m := by
    induction m using Extend.induction_on with
    | zero => rw [map_zero, smul_zero]
    | add m m' h h' => rw [map_add, smul_add, h, h']
    | tmul s m => rw [Extend.map_tmul, Extend.tmul_smul_tmul, one_mul, LinearMap.lsmul_apply]
  have h₀ (m : Extend R S N) (hm : ∀ l, ((1 : S) ⊗ₜ[R] h l) • m = 0) : m = 0 := by
    obtain ⟨l⟩ := ‹Nonempty ι›
    exact Extend.map_injective (hinj l) ((hmul l m).trans ((hm l).trans (map_zero _).symm))
  have h₁ (m : Extend R S N) (hm : ∀ l, κ (1 ⊗ₜ h l) • m = 0) : m = 0 := by
    obtain ⟨m, rfl⟩ := τ.surjective m
    rw [h₀ m fun l => τ.injective (by rw [hτH, hm, map_zero]), map_zero]
  have := Module.finitePresentation_of_finite R Q
  obtain ⟨φ, hφB, hφA, hφW⟩ := exists_semilinear_hom hevi hevB hevA hrange hσA hσH hτB hτH hs hκ
    h₀ h₁ (w := w) (fun l φ q => hi' (by rw [hev, hev, hw, hiH])) hM
  exact exists_retract_twistedCommutators hR hA hB hY w hwop hwY ψ θ hθ η hη φ hφB hφA M hφW

end StatementNotions.GenusOne
