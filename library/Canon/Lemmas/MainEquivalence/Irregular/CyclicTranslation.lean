/-
Cyclic modules over functions on a group and operators on a base.
-/
import Canon.Lemmas.MainEquivalence.Irregular.IrregularModules
import Canon.Lemmas.MainEquivalence.Irregular.LongProducts
import Canon.Lemmas.MainEquivalence.Irregular.StableComponents

/-!
# Cyclic modules of translations

Let the Lie algebra of a group act on a module over the functions on the group and over operators on
a base, along its translations of functions. A weight vector on which the Lie algebra acts through
the operators generates a module of translations. If the product of the symbols of the lowering
operators vanishes on its covectors and these operators are injective, the vector is zero.

## Main definitions

* `HopfAlgebra.TriangularFrame.lieRep`: modules over the Lie algebra as weighted representations.

## Main results

* `HopfAlgebra.TriangularFrame.eq_zero_of_relations`: the vector is zero.
-/

noncomputable section

open scoped TensorProduct
open RootPairing MvPolynomial

universe u

/-- Let a map act like a derivation of the functions, and on the generators of a module like an
operator of order one. It differs from this operator by a map that respects the filtration. -/
theorem DifferentialFrame.sub_nf_smul_mem_spanFiltration {R D M : Type*} [CommRing R] [Ring D]
    {n : ℕ} {Φ : DifferentialFrame R D n} [AddCommGroup M] [Module D M] {δ : Derivation ℤ R R}
    {f : M →+ M} (hf : ∀ a m, f (Φ.coeff a • m) = Φ.coeff (δ a) • m + Φ.coeff a • f m)
    (hop : ∀ l m, f (Φ.op l • m) = Φ.op l • f m) {s : MvPolynomial (Fin n) R}
    (hs : s.IsHomogeneous 1) {S : Set M} (hS : Submodule.span D S = ⊤)
    (hfS : ∀ x ∈ S, f x = Φ.nf s • x) {j : ℕ} {m : M}
    (hm : m ∈ (Φ.spanFiltration S hS).level j) :
    f m - Φ.nf s • m ∈ (Φ.spanFiltration S hS).level j := by
  induction hm using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_, ⟨p, hp, rfl⟩, g, hg, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨Φ.nf (coeffDerivation δ p) +
      (Φ.nf p * Φ.nf s - Φ.nf s * Φ.nf p), add_mem (Φ.nf_mem_orderLT
        (coeffDerivation_mem_polyLT δ hp)) ?_, g, hg, ?_⟩
    · rcases j with _ | j
      · rw [polyLT_zero] at hp
        obtain rfl : p = 0 := hp
        rw [map_zero, zero_mul, mul_zero, sub_zero]
        exact zero_mem _
      · exact Φ.commutator_mem_orderLT (a := j) (b := 1) (Φ.nf_mem_orderLT hp)
          (Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT hs))
    · refine (congrArg (· - _) (leibniz_nf_smul hf hop p g)).trans ?_
      rw [hfS g hg, add_smul, sub_smul, mul_smul, mul_smul, add_sub_assoc]
      rfl
  | zero => rw [map_zero, smul_zero, sub_zero]; exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, smul_add, add_sub_add_comm]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [map_neg, smul_neg, ← neg_sub']
    exact neg_mem hx

namespace HopfAlgebra.TriangularFrame

open PointDerivation (leftInvariant leftInvariant_lie)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base} (F : TriangularFrame φ b)

section Representation

variable {V : Type*} [AddCommGroup V] [Module k V] (t : PointDerivation k H →ₗ[k] Module.End k V)

variable (φ) in
/-- The vectors of one weight in a module over the Lie algebra. -/
def lieWeight (χ : X) : Submodule k V :=
  ⨅ l : X →+ k, Module.End.eigenspace (t (torusLie φ l)) (l χ)

variable {t}

theorem mem_lieWeight {χ : X} {x : V} :
    x ∈ lieWeight φ t χ ↔ ∀ l : X →+ k, t (torusLie φ l) x = l χ • x := by
  simp only [lieWeight, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

theorem iSupIndep_lieWeight [CharZero k] [Module.Free ℤ X] (h : ⨆ χ, lieWeight φ t χ = ⊤) :
    iSupIndep (lieWeight φ t) := by
  have hc (l m : X →+ k) : Commute (t (torusLie φ l)) (t (torusLie φ m)) := by
    refine LinearMap.ext fun a => ?_
    have ha : a ∈ ⨆ χ, lieWeight φ t χ := h ▸ Submodule.mem_top
    rw [Module.End.mul_apply, Module.End.mul_apply]
    induction ha using Submodule.iSup_induction' with
    | mem χ a ha =>
      have ha := mem_lieWeight.1 ha
      rw [ha, ha, map_smul, map_smul, ha, ha, smul_comm]
    | zero => simp only [map_zero]
    | add a c _ _ ha hc => simp only [map_add, ha, hc]
  have h := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun l : X →+ k => t (torusLie φ l))
    fun l m c => Module.End.mapsTo_maxGenEigenspace_of_comm (hc m l) c
  have hinj : Function.Injective fun (χ : X) (l : X →+ k) => l χ := fun χ ψ h => by
    by_contra hne
    obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) hne
    exact hl (congrFun h l)
  exact (h.comp hinj).mono fun χ => iInf_mono fun l => Module.End.eigenspace_le_maxGenEigenspace

/-- **A module over the Lie algebra that is spanned by weight vectors** as a weighted
representation. -/
def lieRep [CharZero k] [Module.Free ℤ X]
    (ht : ∀ ξ ζ x, t ⁅ξ, ζ⁆ x = t ξ (t ζ x) - t ζ (t ξ x)) (h : ⨆ χ, lieWeight φ t χ = ⊤) :
    Base.WeightRep k b V where
  wt := lieWeight φ t
  e i := t (F.e i)
  f i := t (F.f i)
  iSupIndep_wt := iSupIndep_lieWeight h
  iSup_wt := h
  e_mem i μ x hx := mem_lieWeight.2 fun l => by
    have h1 := ht (torusLie φ l) (F.e i) x
    rw [F.lie_torus_e, map_smul, LinearMap.smul_apply, mem_lieWeight.1 hx, map_smul] at h1
    rw [map_add, add_smul, h1, add_sub_cancel]
  f_mem i μ x hx := mem_lieWeight.2 fun l => by
    have h1 := ht (torusLie φ l) (F.f i) x
    rw [F.lie_torus_f, map_smul, LinearMap.smul_apply, mem_lieWeight.1 hx, map_smul, neg_smul] at h1
    rw [map_sub, sub_smul, sub_eq_add_neg, h1, add_sub_cancel]
  comm i j μ x hx := by
    refine (ht (F.e i) (F.f j) x).symm.trans ?_
    rw [F.lie_e_f]
    split_ifs with h
    · subst h
      exact mem_lieWeight.1 hx _
    · rw [map_zero, LinearMap.zero_apply]

end Representation

section Nilpotent

variable [CharZero k] [Module.Free ℤ X]

variable {D M : Type*} [Ring D] [Algebra k D] [AddCommGroup M] [Module k M] [Module (H ⊗[k] D) M]

/-- Long products of operators that are derivations along the raising operators kill a multiple of
an element which they kill. -/
theorem prod_smul_eq_zero {g : b.support → Module.End k M}
    (hg : ∀ i (a : H) (d : D) m, g i ((a ⊗ₜ[k] d) • m) =
      (F.functionRep.e i a ⊗ₜ[k] d) • m + (a ⊗ₜ[k] d) • g i m) (w : List b.support) {p q : ℕ}
    (hw : p + q ≤ w.length) {a : H} (d : D) {m : M}
    (ha : ∀ w : List b.support, p ≤ w.length → (w.map F.functionRep.e).prod a = 0)
    (hm : ∀ w : List b.support, q ≤ w.length → (w.map g).prod m = 0) :
    (w.map g).prod ((a ⊗ₜ[k] d) • m) = 0 := by
  induction w using List.reverseRecOn generalizing p q a m with
  | nil =>
    have h0 : a = 0 := ha [] (by simp at hw ⊢; omega)
    simp [h0]
  | append_singleton w i ih =>
    rcases p with _ | p
    · have h0 : a = 0 := ha [] le_rfl
      rw [h0, TensorProduct.zero_tmul, zero_smul, map_zero]
    rcases q with _ | q
    · have h0 : m = 0 := hm [] le_rfl
      rw [h0, smul_zero, map_zero]
    rw [List.length_append, List.length_singleton] at hw
    have h1 := ih (p := p) (q := q + 1) (a := F.functionRep.e i a) (m := m) (by omega)
      (fun u hu => by simpa using ha (u ++ [i]) (by simpa using hu)) hm
    have h2 := ih (p := p + 1) (q := q) (a := a) (m := g i m) (by omega) ha
      fun u hu => by simpa using hm (u ++ [i]) (by simpa using hu)
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      Module.End.mul_apply, hg, map_add, h1, h2, add_zero]

end Nilpotent

section Cyclic

variable [CharZero k] [Module.Free ℤ X] {R D M : Type*} [CommRing R] [Algebra k R] [Ring D]
  [Algebra k D] {n : ℕ}
  (Φ : DifferentialFrame R D n) (hΦ : ∀ a, Φ.coeff (algebraMap k R a) = algebraMap k D a)
  [AddCommGroup M] [Module k M] [Module (H ⊗[k] D) M] [IsScalarTower k (H ⊗[k] D) M]
  [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Fintype ι]
  [P.IsReduced] [IsNoetherianRing R]

include Φ hΦ

/-- **A weight vector on which the Lie algebra acts through the operators is zero** if the lowering
operators are injective and the product of their symbols vanishes on its covectors. -/
theorem eq_zero_of_relations (t : PointDerivation k H →ₗ[k] Module.End k M)
    (ht : ∀ ξ ζ x, t ⁅ξ, ζ⁆ x = t ξ (t ζ x) - t ζ (t ξ x))
    (hsmul : ∀ ξ (a : H) (d : D) m, t ξ ((a ⊗ₜ[k] d) • m) =
      (leftInvariant ξ a ⊗ₜ[k] d) • m + (a ⊗ₜ[k] d) • t ξ m)
    (hf : ∀ i, Function.Injective (t (F.f i))) {v : M} {χ : X}
    (hv : ∀ ξ, ∃ y : H ⊗[k] D, t ξ v = y • v)
    (hχ : ∀ l, t (torusLie φ l) v = l χ • v)
    (hn : ∃ N : ℕ, ∀ w : List b.support, N ≤ w.length → (w.map fun i => t (F.e i)).prod v = 0)
    {s : b.support → MvPolynomial (Fin n) (H ⊗[k] R)} (hs : ∀ i, (s i).IsHomogeneous 1)
    (hsv : ∀ i, t (F.f i) v = (Φ.withCoefficients hΦ H).nf (s i) • v)
    (hirr : ∀ θ ∈ (Φ.withCoefficients hΦ H).characteristicPrimes (Submodule.span (H ⊗[k] D) {v}),
      ∏ i, s i ∈ θ.asIdeal) : v = 0 := by
  let Ψ := Φ.withCoefficients hΦ H
  let N := Submodule.span (H ⊗[k] D) {v}
  have hN (ξ) (x) (hx : x ∈ N) : t ξ x ∈ N := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy⟩ := hv ξ
      rw [Set.mem_singleton_iff.1 hx, hy]
      exact N.smul_mem _ (Submodule.mem_span_singleton_self v)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x hx' hx =>
      induction c using TensorProduct.induction_on with
      | zero => rw [zero_smul, map_zero]; exact zero_mem _
      | add c d hc hd => rw [add_smul, map_add]; exact add_mem hc hd
      | tmul a d => rw [hsmul]; exact add_mem (N.smul_mem _ hx') (N.smul_mem _ hx)
  let t' : PointDerivation k H →ₗ[k] Module.End k N :=
    { toFun := fun ξ =>
        { toFun := fun x => ⟨t ξ x, hN ξ x x.2⟩
          map_add' := fun x y => Subtype.ext (map_add (t ξ) (x : M) y)
          map_smul' := fun c x => Subtype.ext (map_smul (t ξ) c (x : M)) }
      map_add' := fun ξ ζ => LinearMap.ext fun x => Subtype.ext
        (congrArg (fun g : Module.End k M => g x) (map_add t ξ ζ))
      map_smul' := fun c ξ => LinearMap.ext fun x => Subtype.ext
        (congrArg (fun g : Module.End k M => g x) (map_smul t c ξ)) }
  let w : N := ⟨v, Submodule.mem_span_singleton_self v⟩
  have hw : Submodule.span (H ⊗[k] D) {w} = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 x.2
    exact Submodule.mem_span_singleton.2 ⟨y, Subtype.ext hy⟩
  have hsmul' (ξ) (a : H) (d : D) (x : N) : t' ξ ((a ⊗ₜ[k] d) • x) =
      (leftInvariant ξ a ⊗ₜ[k] d) • x + (a ⊗ₜ[k] d) • t' ξ x := Subtype.ext (hsmul ξ a d x)
  have hc (c : k) (y : H ⊗[k] D) (x : N) : y • c • x = c • y • x := by
    rw [← algebraMap_smul (H ⊗[k] D) c x, ← algebraMap_smul (H ⊗[k] D) c (y • x), smul_smul,
      smul_smul, Algebra.commutes]
  have hwt {χ ψ : X} {a : H} (d : D) {x : N} (ha : a ∈ functionWeight φ χ)
      (hx : x ∈ lieWeight φ t' ψ) : (a ⊗ₜ[k] d) • x ∈ lieWeight φ t' (χ + ψ) := by
    refine mem_lieWeight.2 fun l => ?_
    rw [hsmul', mem_functionWeight.1 ha, mem_lieWeight.1 hx, map_add, add_smul,
      ← TensorProduct.smul_tmul', smul_assoc, hc]
  have hN' {p : N → Prop} (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
      (hp : ∀ (a : H) (d : D), p ((a ⊗ₜ[k] d) • w)) (x : N) : p x := by
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 x.2
    obtain rfl : y • w = x := Subtype.ext hy
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => rwa [zero_smul]
    | add y z hy hz => rw [add_smul]; exact hadd _ _ hy hz
    | tmul a d => exact hp a d
  have hww : w ∈ lieWeight φ t' χ := mem_lieWeight.2 fun l => Subtype.ext (hχ l)
  have htop : ⨆ χ, lieWeight φ t' χ = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    refine hN' (p := fun x => x ∈ ⨆ χ, lieWeight φ t' χ) (zero_mem _) (fun _ _ => add_mem)
      (fun a d => ?_) x
    have ha : a ∈ ⨆ χ, functionWeight φ χ := iSup_functionWeight (φ := φ) ▸ Submodule.mem_top
    induction ha using Submodule.iSup_induction' with
    | mem χ a ha => exact Submodule.mem_iSup_of_mem _ (hwt d ha hww)
    | zero => rw [TensorProduct.zero_tmul, zero_smul]; exact zero_mem _
    | add a a' _ _ ha ha' => rw [TensorProduct.add_tmul, add_smul]; exact add_mem ha ha'
  let ρ := F.lieRep (fun ξ ζ x => Subtype.ext (ht ξ ζ x)) htop
  have hρ : F.IsTranslationModule D ρ :=
    { e_smul := fun i => hsmul' (F.e i)
      f_smul := fun i => hsmul' (F.f i)
      smul_mem := fun d _ ha hm => hwt d ha hm
      nilpotent := hN' ⟨0, fun w _ => map_zero _⟩ (fun x y ⟨m, hm⟩ ⟨n, hn⟩ =>
        ⟨max m n, fun w hw => by
          rw [map_add, hm w (le_of_max_le_left hw), hn w (le_of_max_le_right hw), add_zero]⟩)
        fun a d => by
          obtain ⟨p, hp⟩ := F.exists_forall_prod_e_eq_zero a
          obtain ⟨q, hq⟩ := hn
          refine ⟨p + q, fun u hu => F.prod_smul_eq_zero (fun i => hsmul' (F.e i)) u hu d hp ?_⟩
          intro u hu
          refine Subtype.ext (Eq.trans ?_ (hq u hu))
          clear hu
          induction u with
          | nil => rfl
          | cons i u ih =>
            rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply,
              Module.End.mul_apply, ← ih]
            rfl }
  have := Algebra.FiniteType.isNoetherianRing_tensorProduct k H R
  have hw' : Submodule.span (H ⊗[k] D) ((({w} : Finset N) : Set N)) = ⊤ := by
    rwa [Finset.coe_singleton]
  let G := Ψ.spanFiltration _ hw'
  have hG : G.IsGood := DifferentialFrame.spanFiltration_isGood _ hw'
  have : Module.Finite (H ⊗[k] D) N := ⟨⟨_, hw'⟩⟩
  have h := hρ.subsingleton Φ hΦ (fun S hS z hz => ?_) fun i x y hxy =>
    Subtype.ext (hf i (congrArg Subtype.val hxy))
  · exact congrArg Subtype.val (h.elim w 0)
  let _ : Algebra ℚ (H ⊗[k] R) := ((algebraMap k _).comp (algebraMap ℚ k)).toAlgebra
  obtain ⟨i, _, hi⟩ := z.isPrime.prod_mem_iff.1 (hirr z
    (DifferentialFrame.characteristicPrimes_subset_of_injective S.subtype S.injective_subtype hz.1))
  have h1 (a : H ⊗[k] R) (x : N) : t' (F.f i) (Ψ.coeff a • x) =
      Ψ.coeff ((leftInvariant (F.f i)).tensorRight R a) • x + Ψ.coeff a • t' (F.f i) x := by
    induction a using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_smul, add_zero]
    | add a b ha hb =>
      rw [map_add, add_smul, map_add, ha, hb, map_add, map_add, add_smul, add_smul,
        add_add_add_comm]
    | tmul a r => exact hsmul' (F.f i) a (Φ.coeff r) x
  have h2 (l) (x : N) : t' (F.f i) (Ψ.op l • x) = Ψ.op l • t' (F.f i) x := by
    refine (hsmul' (F.f i) 1 (Φ.op l) x).trans ?_
    rw [Derivation.map_one_eq_zero, TensorProduct.zero_tmul, zero_smul, zero_add]
    rfl
  have h3 (j) (x : N) (hx : x ∈ G.level j) : t' (F.f i) x - Ψ.nf (s i) • x ∈ G.level j :=
    DifferentialFrame.sub_nf_smul_mem_spanFiltration (f := (t' (F.f i)).toAddMonoidHom) h1 h2
      (hs i) hw' (fun x hx => by
        rw [Finset.mem_singleton.1 (Finset.mem_coe.1 hx)]
        exact Subtype.ext (hsv i)) hx
  let f : S →+ S :=
    { toFun := fun x => ⟨t' (F.f i) x, hS.f_mem i x x.2⟩
      map_zero' := Subtype.ext (map_zero (t' (F.f i)))
      map_add' := fun x y => Subtype.ext (map_add (t' (F.f i)) (x : N) y) }
  have hG' := hG.comap (N := S) S.subtype S.injective_subtype
  rw [hG'.characteristicPrimes_eq] at hz
  refine ⟨i, fun y hy => hG'.coeffDerivation_mem (f := f) (fun a x => Subtype.ext (h1 a x))
    (fun l x => Subtype.ext (h2 l x)) (hs i) (fun j x hx => h3 j x hx) ?_ hi hy⟩
  exact ⟨⟨z.isPrime, hz.1⟩, fun y hy hyz => hz.2 (y := ⟨y, hy.1⟩) hy.2 hyz⟩

end Cyclic

end HopfAlgebra.TriangularFrame
