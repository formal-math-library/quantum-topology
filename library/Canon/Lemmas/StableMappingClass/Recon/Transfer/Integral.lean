import Canon.Lemmas.StableMappingClass.Recon.Transfer.Basic

/-!
# Integration along the fibres of a surface fibration

Transfers exist by filling, and two transfers that start at the same value differ by a boundary,
so evaluating a cocycle on a transfer gives a class of the base that does not depend on the
transfer.

## Main results

* `StableMappingClass.FibreTransfer.exists_isTransfer`: transfers exist.
* `StableMappingClass.FibreTransfer.IsTransfer.integral_sub_mem_coboundaries`: independence of
  the transfer.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace StableMappingClass.FibreTransfer

open Classifying

variable {k : Type u} [CommRing k] {E E' B B' B'' : SSet.{u}} {p : E ⟶ B} {e : E _⦋2⦌ → k}

/-- Pulling the value of a coboundary through a chain. -/
theorem value_coboundary {m j : ℕ} (a : E _⦋j⦌ → k)
    (c : Chains k (E ⊗ Δ[m] : SSet.{u}) (j + 1)) :
    Finsupp.linearCombination k (lift (SSet.coboundary a)) c =
      Finsupp.linearCombination k (lift a) (chainBoundary j c) := by
  rw [lift, ← SSet.coboundary_pullCochain, linearCombination_coboundary]

/-- **Transfers exist** along every map to the base, starting at every value. -/
theorem exists_isTransfer (hp : IsSurfaceFibration p e) (f : B' ⟶ B) (r : k) :
    ∃ T, IsTransfer p e r f T := by
  classical
  let P (n : ℕ) (T : B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) (n + 2)) : Prop :=
    (∀ σ, T σ ∈ supp (over p (f.app _ σ)) (n + 2)) ∧
    (∀ σ, chainBoundary (n + 1) (faces T σ) = 0) ∧
    ∀ a : E _⦋n + 2⦌ → k, HEq a e → n = 0 →
      ∀ σ, Finsupp.linearCombination k (lift a) (faces T σ) = 0
  choose z hzmem hzcyc hzval using hp.exists_cycle
  let T₀ : B' _⦋0⦌ → Chains k (E ⊗ Δ[0] : SSet.{u}) 2 := fun v => r • z (f.app _ v)
  have hcyc₀ : ∀ v, chainBoundary 1 (T₀ v) = 0 := fun v => by simp [T₀, hzcyc]
  have hval₀ : ∀ v, Finsupp.linearCombination k (lift e) (T₀ v) = r := fun v => by
    rw [map_smul, hzval, smul_eq_mul, mul_one]
  have h₀ : P 0 T₀ := by
    refine ⟨fun v => Submodule.smul_mem _ _ (hzmem _), fun σ => ?_, fun a ha _ σ => ?_⟩
    · rw [chainBoundary_faces, show (fun τ => chainBoundary 1 (T₀ τ)) = 0 from funext hcyc₀,
        map_zero]
      rfl
    · rw [eq_of_heq ha, value_faces,
        show (fun τ => Finsupp.linearCombination k (lift e) (T₀ τ)) = fun _ => r
        from funext hval₀]
      simp [SSet.coboundary, Fin.sum_univ_two]
  have step : ∀ n (T : {T // P n T}), ∃ T' : {T // P (n + 1) T},
      ∀ σ, chainBoundary (n + 2) (T'.1 σ) = faces T.1 σ := by
    rintro n ⟨T, hmem, hcyc, hval⟩
    have hfill : ∀ σ, ∃ d ∈ supp (over p (f.app _ σ)) (n + 3),
        chainBoundary (n + 2) d = faces T σ := fun σ => by
      cases n with
      | zero =>
        exact hp.fill_two _ _ (faces_mem_over p f hmem σ) (hcyc σ) (hval e HEq.rfl rfl σ)
      | succ n => exact hp.fill _ _ (faces_mem_over p f hmem σ) (hcyc σ)
    choose d hdmem hd using hfill
    refine ⟨⟨d, hdmem, fun σ => ?_, fun _ _ h => absurd h (Nat.succ_ne_zero n)⟩, hd⟩
    rw [chainBoundary_faces, show (fun τ => chainBoundary (n + 2) (d τ)) = faces T from funext hd,
      faces_faces]
  choose next hnext using step
  let T : ∀ n, {T // P n T} := fun n => Nat.rec ⟨T₀, h₀⟩ next n
  exact ⟨fun n => (T n).1, fun n => (T n).2.1, hcyc₀, fun n => hnext n (T n), hval₀⟩

variable {r r' : k} {f : B' ⟶ B} {T T' : ∀ n, B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) (n + 2)}

/-- The difference of two transfers starts at the difference of the values. -/
theorem IsTransfer.sub (hT : IsTransfer p e r f T) (hT' : IsTransfer p e r' f T') :
    IsTransfer p e (r - r') f (T - T') where
  mem n σ := Submodule.sub_mem _ (hT.mem n σ) (hT'.mem n σ)
  cycle v := by simp [hT.cycle, hT'.cycle]
  boundary n σ := by simp [hT.boundary, hT'.boundary]
  value v := (map_sub _ _ _).trans (congrArg₂ _ (hT.value v) (hT'.value v))

/-- A transfer along a map gives one along every composite to it. -/
theorem IsTransfer.comp (hT : IsTransfer p e r f T) (g : B'' ⟶ B') :
    IsTransfer p e r (g ≫ f) fun n σ => T n (g.app _ σ) where
  mem n σ := hT.mem n _
  cycle v := hT.cycle _
  boundary n σ := by
    rw [hT.boundary, faces_apply, faces_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show B'.δ i (g.app _ σ) = g.app _ (B''.δ i σ) from (NatTrans.naturality_apply g _ σ).symm]
  value v := hT.value _

/-- A map of fibrations takes transfers to transfers. -/
theorem IsTransfer.map {p' : E' ⟶ B'} {g : B'' ⟶ B'} {φ : E' ⟶ E}
    {S : ∀ n, B'' _⦋n⦌ → Chains k (E' ⊗ Δ[n] : SSet.{u}) (n + 2)}
    (hS : IsTransfer p' (SSet.pullCochain φ e) r g S) (hφ : φ ≫ p = p' ≫ f) :
    IsTransfer p e r (g ≫ f) fun n σ => chainMap (φ ▷ Δ[n]) (n + 2) (S n σ) where
  mem n σ := by
    refine chainMap_mem_supp _ (fun s hs => ?_) (hS.mem n σ)
    change (φ ≫ p).app _ s.1 =
      B.map (SSet.stdSimplex.objEquiv s.2).op (f.app _ (g.app _ σ))
    rw [hφ, show (p' ≫ f).app _ s.1 = f.app _ (p'.app _ s.1) from rfl,
      show p'.app _ s.1 = _ from hs, NatTrans.naturality_apply f]
  cycle v := by rw [← chainMap_chainBoundary, hS.cycle, map_zero]
  boundary n σ := by
    rw [← chainMap_chainBoundary, hS.boundary, faces_apply, faces_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ← chainMap_comp, ← chainMap_comp, ← whisker_exchange]
  value v := by
    rw [← linearCombination_pullCochain]
    exact hS.value v

/-- The integral commutes with the coboundaries. -/
theorem IsTransfer.coboundary_integral (hT : IsTransfer p e r f T) {n : ℕ}
    (a : E _⦋n + 2⦌ → k) :
    SSet.coboundary (integral (T n) a) = integral (T (n + 1)) (SSet.coboundary a) := by
  funext σ
  rw [integral_apply, value_coboundary, hT.boundary, value_faces]
  rfl

/-- The integral of a coboundary is one. -/
theorem IsTransfer.integral_mem_coboundaries_of_mem (hT : IsTransfer p e r f T) {n : ℕ}
    {a : E _⦋n + 2⦌ → k} (ha : a ∈ coboundaries k E (n + 2)) :
    integral (T n) a ∈ coboundaries k B' n := by
  obtain ⟨v, rfl⟩ := mem_coboundaries_succ.1 ha
  cases n with
  | zero =>
    refine (Submodule.mem_bot k).2 (funext fun σ => ?_)
    rw [integral_apply]
    exact (value_coboundary v _).trans (by rw [hT.cycle, map_zero]; rfl)
  | succ n => exact mem_coboundaries_succ.2 ⟨integral (T n) v, hT.coboundary_integral v⟩

/-- A transfer that starts at zero integrates cocycles to coboundaries. -/
theorem IsTransfer.integral_mem_coboundaries (hT : IsTransfer p e 0 f T)
    (hp : IsSurfaceFibration p e) {n : ℕ} {a : E _⦋n + 2⦌ → k} (ha : SSet.coboundary a = 0) :
    integral (T n) a ∈ coboundaries k B' n := by
  classical
  let P (n : ℕ) (H : B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) (n + 3)) : Prop :=
    (∀ σ, H σ ∈ supp (over p (f.app _ σ)) (n + 3)) ∧
      faces (fun τ => chainBoundary (n + 2) (H τ)) = faces (T n)
  choose H₀ hH₀mem hH₀ using fun v =>
    hp.fill_two (f.app _ v) _ (hT.mem 0 v) (hT.cycle v) (hT.value v)
  have step : ∀ n (H : {H // P n H}), ∃ H' : {H // P (n + 1) H},
      ∀ σ, chainBoundary (n + 3) (H'.1 σ) = T (n + 1) σ - faces H.1 σ := by
    rintro n ⟨H, hmem, hH⟩
    choose d hdmem hd using fun σ => hp.fill (f.app _ σ) (T (n + 1) σ - faces H σ)
      (Submodule.sub_mem _ (hT.mem (n + 1) σ) (faces_mem_over p f hmem σ))
      (by rw [map_sub, hT.boundary, chainBoundary_faces, hH, sub_self])
    refine ⟨⟨d, hdmem, ?_⟩, hd⟩
    funext σ
    rw [show (fun τ => chainBoundary (n + 3) (d τ)) = T (n + 1) - faces H from funext hd,
      map_sub, Pi.sub_apply, faces_faces, sub_zero]
  choose next hnext using step
  let H : ∀ n, {H // P n H} := fun n =>
    Nat.rec ⟨H₀, hH₀mem, congrArg faces (funext hH₀)⟩ next n
  have hzero : ∀ {m j} (c : Chains k (E ⊗ Δ[m] : SSet.{u}) j),
      Finsupp.linearCombination k (lift (0 : E _⦋j⦌ → k)) c = 0 := fun c => by
    rw [show lift (0 : E _⦋_⦌ → k) = 0 from rfl, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  cases n with
  | zero =>
    refine (Submodule.mem_bot k).2 (funext fun σ => ?_)
    rw [integral_apply, ← hH₀, ← value_coboundary, ha, hzero]
    rfl
  | succ n =>
    refine mem_coboundaries_succ.2
      ⟨fun τ => Finsupp.linearCombination k (lift a) ((H n).1 τ), funext fun σ => ?_⟩
    have h := congrArg (Finsupp.linearCombination k (lift a)) (hnext n (H n) σ)
    rw [← value_coboundary, ha, hzero, map_sub, value_faces] at h
    exact (sub_eq_zero.1 h.symm).symm

/-- **The integral does not depend on the transfer.** -/
theorem IsTransfer.integral_sub_mem_coboundaries (hT : IsTransfer p e r f T)
    (hT' : IsTransfer p e r f T') (hp : IsSurfaceFibration p e) {n : ℕ} {a : E _⦋n + 2⦌ → k}
    (ha : SSet.coboundary a = 0) :
    integral (T n) a - integral (T' n) a ∈ coboundaries k B' n := by
  have h := hT.sub hT'
  rw [sub_self] at h
  convert h.integral_mem_coboundaries hp ha using 1
  funext σ
  exact (map_sub (Finsupp.linearCombination k (lift a)) _ _).symm

end StableMappingClass.FibreTransfer
