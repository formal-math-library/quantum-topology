import Canon.Lemmas.ChainFactorization.EilenbergZilber.ShuffleSum
import Canon.Lemmas.ChainFactorization.ShuffleComposition
import Canon.Lemmas.FieldTheoryResults.BlobAction.PairingBasic

/-!
# Pairings of simplicial chains by shuffles, on simplices

A pairing `K × L → M` of simplicial sets induces a pairing of chains by the shuffle map. On two
simplices it is a signed sum over shuffles, and it is associative on simplices when the pairings
of simplices are.

## Main definitions

* `StatementNotions.ChainPairing.simplexChain R σ`: the chain of a simplex.
* `StatementNotions.ChainPairing.chainLift R f`: the linear map on chains with given values on the
  simplices.

## Main results

* `StatementNotions.ChainPairing.pairing_ezHom`: the pairing of two simplices.
* `StatementNotions.ChainPairing.ezHom_assoc_apply`: associativity on simplices.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite
open ChainFactorization ChainFactorization.EilenbergZilber FieldTheoryResults.BlobAction
open scoped TensorProduct

universe u

noncomputable section

namespace StatementNotions.ChainPairing

variable (R : Type u) [CommRing R] {K L M N P Q : SSet.{u}}

/-- The chain of a simplex. -/
def simplexChain {n : ℕ} (σ : K _⦋n⦌) : (K.chainComplex (ModuleCat.of R R)).X n :=
  (K.ιChainComplex (R := ModuleCat.of R R) σ).hom 1

/-- Linear maps on chains are determined on the simplices. -/
theorem chain_ext {n : ℕ} {A : Type u} [AddCommGroup A] [Module R A]
    {f g : (K.chainComplex (ModuleCat.of R R)).X n →ₗ[R] A}
    (h : ∀ σ, f (simplexChain R σ) = g (simplexChain R σ)) : f = g := by
  have : ModuleCat.ofHom f = ModuleCat.ofHom g :=
    Sigma.hom_ext _ _ fun σ => ModuleCat.hom_ext (LinearMap.ext_ring (h σ))
  exact congr_arg ModuleCat.Hom.hom this

/-- The boundary of a simplex. -/
theorem d_simplexChain {n : ℕ} (σ : K _⦋n + 1⦌) :
    ((K.chainComplex (ModuleCat.of R R)).d (n + 1) n).hom (simplexChain R σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplexChain R (K.δ i σ) := by
  refine (congr(ModuleCat.Hom.hom $(SSet.ιChainComplex_d K (ModuleCat.of R R) σ) 1)).trans ?_
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
    rfl

/-- The linear map on chains with given values on the simplices. -/
def chainLift {n : ℕ} {A : Type u} [AddCommGroup A] [Module R A] (f : K _⦋n⦌ → A) :
    (K.chainComplex (ModuleCat.of R R)).X n →ₗ[R] A :=
  (Limits.Sigma.desc fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R A (f σ)) :
    (K.chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R A).hom

/-- The value on a simplex. -/
theorem chainLift_simplexChain {n : ℕ} {A : Type u} [AddCommGroup A] [Module R A]
    (f : K _⦋n⦌ → A) (σ : K _⦋n⦌) : chainLift R f (simplexChain R σ) = f σ :=
  (congr(ModuleCat.Hom.hom $(Limits.Sigma.ι_desc (fun σ => ModuleCat.ofHom
    (LinearMap.toSpanSingleton R A (f σ))) σ) 1)).trans (one_smul R (f σ))

/-- A map of simplicial sets on the chain of a simplex. -/
theorem chainComplexMap_simplexChain (φ : K ⟶ L) {n : ℕ} (σ : K _⦋n⦌) :
    ((SSet.chainComplexMap φ (ModuleCat.of R R)).f n).hom (simplexChain R σ) =
      simplexChain R (φ.app _ σ) :=
  congr(ModuleCat.Hom.hom $(SSet.ι_chainComplexMap_f (X := K) (Y := L) (f := φ)
    (R := ModuleCat.of R R) σ) 1)

section Pairing

variable (pr : ∀ n : ℕ, K _⦋n⦌ → L _⦋n⦌ → M _⦋n⦌)
  (hpr : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : K _⦋n⦌) (b : L _⦋n⦌),
    M.map θ.op (pr n a b) = pr m (K.map θ.op a) (L.map θ.op b))

/-- The summand of one shuffle: the pairing of the two degenerated simplices. -/
def shuffleTerm {n p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (S : Finset ℕ) :
    (M.chainComplex (ModuleCat.of R R)).X n :=
  simplexChain R (pr n (K.map (gop n p (EZ.lv S) (EZ.lv_mono S)).op a)
    (L.map (gop n q (fun x => x - EZ.lv S x) (EZ.bmono S)).op b))

/-- The pairing of two simplices is the signed sum over shuffles of the pairings of their
degenerations. -/
theorem pairing_ezHom {n p q : ℕ} (h : p + q = n) (a : K _⦋p⦌) (b : L _⦋q⦌) :
    pairing (ezHom R pr hpr) h (simplexChain R a) (simplexChain R b) =
      ∑ S ∈ (Finset.range n).powersetCard p, EZ.sgn p S • shuffleTerm R pr a b S := by
  have key : T R n a b ≫ (ezHom R pr hpr).f n =
        ∑ S ∈ (Finset.range n).powersetCard p, EZ.sgn p S •
          M.ιChainComplex (R := ModuleCat.of R R)
            (pr n (K.map (gop n p (EZ.lv S) (EZ.lv_mono S)).op a)
              (L.map (gop n q (fun x => x - EZ.lv S x) (EZ.bmono S)).op b)) := by
    refine (T_ezX h a b).trans ?_
    rw [ezF]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Fmk_eq _ _ (EZ.lv_mono S) (EZ.bmono S)]
  have e := congr(ModuleCat.Hom.hom $key 1)
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply] at e
  refine Eq.trans ?_ e
  unfold T
  erw [HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _
    (show ComplexShape.π (.down ℕ) (.down ℕ) (.down ℕ) (p, q) = n from h)]
  rfl

end Pairing

section Associativity

variable (f : ∀ n : ℕ, K _⦋n⦌ → L _⦋n⦌ → P _⦋n⦌) (f' : ∀ n : ℕ, P _⦋n⦌ → M _⦋n⦌ → N _⦋n⦌)
  (g : ∀ n : ℕ, L _⦋n⦌ → M _⦋n⦌ → Q _⦋n⦌) (g' : ∀ n : ℕ, K _⦋n⦌ → Q _⦋n⦌ → N _⦋n⦌)

open Classical in
/-- The triple pairing of three degenerated simplices along three functions. -/
def tripleTerm {n p q r : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (c : M _⦋r⦌) (u v w : ℕ → ℕ) :
    (N.chainComplex (ModuleCat.of R R)).X n :=
  if h : Monotone (fun x => u (min x n)) ∧ Monotone (fun x => v (min x n)) ∧
      Monotone (fun x => w (min x n)) then
    simplexChain R (f' n (f n (K.map (gop n p _ h.1).op a) (L.map (gop n q _ h.2.1).op b))
      (M.map (gop n r _ h.2.2).op c))
  else 0

/-- The triple pairing sees the functions on `[0, n]` only. -/
theorem tripleTerm_congr {n p q r : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (c : M _⦋r⦌)
    (u u' v v' w w' : ℕ → ℕ) (hu : ∀ x ≤ n, u x = u' x)
    (hv : ∀ x ≤ n, v x = v' x) (hw : ∀ x ≤ n, w x = w' x) :
    tripleTerm R f f' (n := n) a b c u v w = tripleTerm R f f' a b c u' v' w' := by
  have e1 : (fun x => u (min x n)) = fun x => u' (min x n) :=
    funext fun x => hu _ (min_le_right _ _)
  have e2 : (fun x => v (min x n)) = fun x => v' (min x n) :=
    funext fun x => hv _ (min_le_right _ _)
  have e3 : (fun x => w (min x n)) = fun x => w' (min x n) :=
    funext fun x => hw _ (min_le_right _ _)
  unfold tripleTerm
  by_cases h : Monotone (fun x => u (min x n)) ∧ Monotone (fun x => v (min x n)) ∧
      Monotone (fun x => w (min x n))
  · rw [dif_pos h, dif_pos (e1 ▸ e2 ▸ e3 ▸ h)]
    simp only [e1, e2, e3]
  · rw [dif_neg h, dif_neg (e1 ▸ e2 ▸ e3 ▸ h)]

/-- The triple pairing along monotone functions. -/
theorem tripleTerm_eq {n p q r : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (c : M _⦋r⦌)
    {u u' v v' w w' : ℕ → ℕ} (hu : Monotone u) (hv : Monotone v) (hw : Monotone w)
    (hu' : Monotone u') (hv' : Monotone v') (hw' : Monotone w')
    (eu : ∀ x ≤ n, min (u x) p = min (u' x) p) (ev : ∀ x ≤ n, min (v x) q = min (v' x) q)
    (ew : ∀ x ≤ n, min (w x) r = min (w' x) r) :
    simplexChain R (f' n (f n (K.map (gop n p u hu).op a) (L.map (gop n q v hv).op b))
      (M.map (gop n r w hw).op c)) = tripleTerm R f f' a b c u' v' w' := by
  have hc : ∀ {t : ℕ → ℕ}, Monotone t → Monotone fun x => t (min x n) :=
    fun ht => ht.comp fun _ _ h => min_le_min_right n h
  rw [tripleTerm, dif_pos ⟨hc hu', hc hv', hc hw'⟩,
    gop_ext hu (hc hu') (fun x hx => by rw [min_eq_left hx]; exact eu x hx),
    gop_ext hv (hc hv') (fun x hx => by rw [min_eq_left hx]; exact ev x hx),
    gop_ext hw (hc hw') (fun x hx => by rw [min_eq_left hx]; exact ew x hx)]

variable (hf : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : K _⦋n⦌) (b : L _⦋n⦌),
    P.map θ.op (f n a b) = f m (K.map θ.op a) (L.map θ.op b))
  (hf' : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : P _⦋n⦌) (b : M _⦋n⦌),
    N.map θ.op (f' n a b) = f' m (P.map θ.op a) (M.map θ.op b))
  (hg : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : L _⦋n⦌) (b : M _⦋n⦌),
    Q.map θ.op (g n a b) = g m (L.map θ.op a) (M.map θ.op b))
  (hg' : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : K _⦋n⦌) (b : Q _⦋n⦌),
    N.map θ.op (g' n a b) = g' m (K.map θ.op a) (Q.map θ.op b))
  (H : ∀ (n : ℕ) (a : K _⦋n⦌) (b : L _⦋n⦌) (c : M _⦋n⦌), f' n (f n a b) c = g' n a (g n b c))

include H in
/-- The pairings are associative on simplices. -/
theorem ezHom_assoc_apply {p q r n : ℕ} (h : p + q + r = n) (h' : p + (q + r) = n)
    (a : K _⦋p⦌) (b : L _⦋q⦌) (c : M _⦋r⦌) :
    pairing (ezHom R f' hf') h
        (pairing (ezHom R f hf) rfl (simplexChain R a) (simplexChain R b)) (simplexChain R c) =
      pairing (ezHom R g' hg') h' (simplexChain R a)
        (pairing (ezHom R g hg) rfl (simplexChain R b) (simplexChain R c)) := by
  rw [pairing_ezHom R f hf (rfl : p + q = p + q) a b, pairing_ezHom R g hg (rfl : q + r = q + r) b c]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  have eL : ∀ T, pairing (ezHom R f' hf') h (shuffleTerm R f a b T) (simplexChain R c) =
      ∑ S ∈ (Finset.range n).powersetCard (p + q),
        EZ.sgn (p + q) S • shuffleTerm R f' _ c S := fun T => pairing_ezHom R f' hf' h _ c
  have eR : ∀ U, pairing (ezHom R g' hg') h' (simplexChain R a) (shuffleTerm R g b c U) =
      ∑ A ∈ (Finset.range n).powersetCard p,
        EZ.sgn p A • shuffleTerm R g' a _ A := fun U => pairing_ezHom R g' hg' h' a _
  simp only [eL, eR, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (t := (Finset.range n).powersetCard p)]
  have key := Shuffle.sum_pairs_eq (p := p) (q := q) h (tripleTerm R f f' (n := n) a b c)
    (tripleTerm_congr R f f' a b c)
  refine Eq.trans ?_ (key.trans ?_)
  · refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => ?_
    congr 1
    · exact mul_comm _ _
    have hS' := Finset.mem_powersetCard.1 hS
    have hT' := Finset.mem_powersetCard.1 hT
    rw [shuffleTerm, hf, map_map_gop, map_map_gop]
    refine tripleTerm_eq R f f' a b c _ _ _ ((EZ.lv_mono T).comp (EZ.lv_mono S))
      ((EZ.bmono T).comp (EZ.lv_mono S)) (EZ.bmono S) (fun x _ => ?_) (fun x _ => ?_)
      fun _ _ => rfl
    all_goals
      have := EZ.lv_le_card S x
      rw [min_eq_left (a := EZ.lv S x) (by omega)]
  · refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun U hU => ?_
    congr 1
    · exact mul_comm _ _
    have hA' := Finset.mem_powersetCard.1 hA
    rw [shuffleTerm, hg, map_map_gop, map_map_gop, ← H]
    refine (tripleTerm_eq R f f' a b c _ _ _ (EZ.lv_mono A)
      ((EZ.lv_mono U).comp (EZ.bmono A)) ((EZ.bmono U).comp (EZ.bmono A))
      (fun _ _ => rfl) (fun x hx => ?_) fun x hx => ?_).symm
    all_goals
      have h2 : x - EZ.lv A x ≤ q + r := by
        have := EZ.lv_le_add A hx
        rw [EZ.lv_of_subset hA'.1 le_rfl, hA'.2] at this
        omega
      simp only [Function.comp_apply]
      rw [min_eq_left (a := x - EZ.lv A x) h2]

end Associativity

end StatementNotions.ChainPairing

end
