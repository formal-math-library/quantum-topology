import Canon.Lemmas.PDG.Derived.ConeHomotopy

/-!
# Cones and retracts up to homotopy

A commutative square gives a morphism of cones (`PDG.Mod.coneMap`). If the source and the target
of `u` retract onto `M₀` and `N₀` by homotopy equivalences, the cone of `u` is homotopy equivalent
to the cone of the induced morphism `M₀ ⟶ N₀` (`PDG.Mod.nonempty_cone_iso_of_retract`): after
changing `u` within its homotopy class the homotopies of the complements act componentwise.
-/

noncomputable section

open CategoryTheory Finset

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}

namespace Mod

variable {M N M' N' : Mod A}

/-- A map of the components of a cone. -/
def coneComp (u : M ⟶ N) (u' : M' ⟶ N') (b : N.carrier →ₗ[A.carrier] N'.carrier)
    (a : M.carrier →ₗ[A.carrier] M'.carrier) :
    (cone u).carrier →ₗ[A.carrier] (cone u').carrier :=
  b.prodMap (a.compLeft (Fin (p - 1)))

/-- A map of the components has the degree of the components. -/
theorem coneComp_mem (u : M ⟶ N) (u' : M' ⟶ N') {b : N.carrier →ₗ[A.carrier] N'.carrier}
    {a : M.carrier →ₗ[A.carrier] M'.carrier} {c : ℤ}
    (hb : ∀ i, ∀ n ∈ N.grading i, b n ∈ N'.grading (i + c))
    (ha : ∀ i, ∀ m ∈ M.grading i, a m ∈ M'.grading (i + c)) (e : ℤ)
    {x : (cone u).carrier} (hx : x ∈ (cone u).grading e) :
    coneComp u u' b a x ∈ (cone u').grading (e + c) := by
  obtain ⟨h₁, h₂⟩ := Submodule.mem_prod.1 hx
  refine Submodule.mem_prod.2 ⟨hb e _ h₁, Submodule.mem_pi.2 fun i _ => ?_⟩
  have := ha _ _ (Submodule.mem_pi.1 h₂ i (Set.mem_univ i))
  rwa [add_right_comm] at this

/-- The morphism of cones of a commutative square. -/
def coneMap {u : M ⟶ N} {u' : M' ⟶ N'} (a : M ⟶ M') (b : N ⟶ N') (h : a ≫ u' = u ≫ b) :
    cone u ⟶ cone u' where
  toLinearMap := coneComp u u' b.toLinearMap a.toLinearMap
  map_mem e x hx := by
    have := coneComp_mem u u' (c := 0) (fun i n hn => by rw [add_zero]; exact b.map_mem i n hn)
      (fun i m hm => by rw [add_zero]; exact a.map_mem i m hm) e hx
    rwa [add_zero] at this
  map_d x := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · refine Eq.trans ?_ (cone_d_fst u' _).symm
      change b.toLinearMap ((cone u).d x).1 = N'.d (b.toLinearMap x.1) + _
      simp only [cone_d_fst, map_add, b.map_d, map_sum, apply_ite b.toLinearMap, map_zero]
      congr 1
      refine sum_congr rfl fun l _ => ?_
      split_ifs
      · exact (congrArg (fun q : M ⟶ N' => q.toLinearMap (x.2 l)) h).symm
      · rfl
    · refine Eq.trans ?_ (cone_d_snd u' _ i).symm
      change a.toLinearMap (((cone u).d x).2 i) = M'.d (a.toLinearMap (x.2 i)) + _
      simp only [cone_d_snd, map_add, a.map_d]
      split_ifs
      · simp
      · rfl

/-- Commutators of componentwise maps that `u` separates are componentwise. -/
theorem commA_iterate_coneComp (u : M ⟶ N) {hM : M.carrier →ₗ[A.carrier] M.carrier}
    {hN : N.carrier →ₗ[A.carrier] N.carrier} (h₁ : ∀ m, u.toLinearMap (hM m) = 0)
    (h₂ : ∀ m, hN (u.toLinearMap m) = 0) (j : ℕ) :
    (commA (M := cone u) (N := cone u))^[j] (coneComp u u hN hM) =
        coneComp u u (commA^[j] hN) (commA^[j] hM) ∧
      (∀ m, u.toLinearMap (commA^[j] hM m) = 0) ∧ ∀ m, commA^[j] hN (u.toLinearMap m) = 0 := by
  induction j with
  | zero => exact ⟨rfl, h₁, h₂⟩
  | succ j ih =>
    obtain ⟨ih, ih₁, ih₂⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih]
    refine ⟨LinearMap.ext fun x => Prod.ext ?_ (funext fun i => ?_), fun m => ?_, fun m => ?_⟩
    · change ((cone u).d (coneComp u u _ _ x)).1 - commA^[j] hN ((cone u).d x).1 =
        N.d (commA^[j] hN x.1) - commA^[j] hN (N.d x.1)
      simp only [cone_d_fst, map_add, map_sum, apply_ite (commA^[j] hN), map_zero, ih₂, ite_self,
        sum_const_zero, add_zero]
      rw [show (∑ l : Fin (p - 1), if l.val + 1 = p - 1 then
          u.toLinearMap ((coneComp u u (commA^[j] hN) (commA^[j] hM) x).2 l) else 0) = 0 from
        sum_eq_zero fun l _ => by rw [show u.toLinearMap
          ((coneComp u u (commA^[j] hN) (commA^[j] hM) x).2 l) = 0 from ih₁ _, ite_self], add_zero]
      rfl
    · change ((cone u).d (coneComp u u _ _ x)).2 i - commA^[j] hM (((cone u).d x).2 i) =
        M.d (commA^[j] hM (x.2 i)) - commA^[j] hM (M.d (x.2 i))
      simp only [cone_d_snd, map_add]
      change M.d (commA^[j] hM (x.2 i)) +
          (if _ : (i : ℕ) = 0 then 0 else commA^[j] hM (x.2 ⟨i - 1, by omega⟩)) - _ = _
      split_ifs
      · rw [map_zero, add_zero, add_zero]
      · rw [add_sub_add_right_eq_sub]
    · change u.toLinearMap (M.d (commA^[j] hM m) - commA^[j] hM (M.d m)) = 0
      rw [map_sub, u.map_d, ih₁, ih₁, map_zero, sub_zero]
    · change N.d (commA^[j] hN (u.toLinearMap m)) - commA^[j] hN (N.d (u.toLinearMap m)) = 0
      rw [← u.map_d, ih₂, ih₂, map_zero, sub_zero]

omit [Fact p.Prime] [CharP k p] in
/-- A null-homotopic idempotent has a homotopy that lies in its image and factors through it. -/
theorem exists_homotopy_conj {Q : M ⟶ M} (hQ : Q ≫ Q = Q)
    (hn : IsNullHomotopic A.carrier (M := M) (N := M) Q.toLinearMap) :
    ∃ h : M.carrier →ₗ[A.carrier] M.carrier,
      (∀ i, ∀ m ∈ M.grading i, h m ∈ M.grading (i + -(((p : ℤ) - 1) * δ))) ∧
        (∀ m, Q.toLinearMap (h m) = h m) ∧ (∀ m, h (Q.toLinearMap m) = h m) ∧
          ∀ m, homotopySum h m = Q.toLinearMap m := by
  have hQ' : ∀ m, Q.toLinearMap (Q.toLinearMap m) = Q.toLinearMap m := fun m =>
    congrArg (fun q : M ⟶ M => q.toLinearMap m) hQ
  obtain ⟨a, ha, ha'⟩ := hn
  refine ⟨Q.toLinearMap.comp (a.comp Q.toLinearMap), fun i m hm => ?_, fun m => hQ' _,
    fun m => congrArg (fun y => Q.toLinearMap (a y)) (hQ' m), fun m => ?_⟩
  · rw [← sub_eq_add_neg]
    exact Q.map_mem _ _ (ha _ _ (Q.map_mem _ _ hm))
  · change homotopySum (fun y => Q.toLinearMap (a (Q.toLinearMap y))) m = _
    rw [← homotopySum_comp_left Q.toLinearMap Q.map_d, ← homotopySum_comp_right Q.map_d,
      show homotopySum a (Q.toLinearMap m) = Q.toLinearMap (Q.toLinearMap m) from (ha' _).symm,
      hQ', hQ']

/-- Cones are invariant under retractions that are homotopy equivalences. -/
theorem nonempty_cone_iso_of_retract {M₀ N₀ : Mod A} (u : M ⟶ N) {rM : M ⟶ M₀} {sM : M₀ ⟶ M}
    {rN : N ⟶ N₀} {sN : N₀ ⟶ N} (hM : sM ≫ rM = 𝟙 M₀)
    (hM' : (toHomotopy A).map (rM ≫ sM) = 𝟙 _) (hN : sN ≫ rN = 𝟙 N₀)
    (hN' : (toHomotopy A).map (rN ≫ sN) = 𝟙 _) :
    Nonempty ((toHomotopy A).obj (cone u) ≅ (toHomotopy A).obj (cone (sM ≫ u ≫ rN))) := by
  let u' : M ⟶ N := (rM ≫ sM) ≫ u ≫ rN ≫ sN
  have hu' : (toHomotopy A).map u' = (toHomotopy A).map u := by
    simp only [u', Functor.map_comp (toHomotopy A) (rM ≫ sM),
      Functor.map_comp (toHomotopy A) u, hM', hN', Category.id_comp, Category.comp_id]
  obtain ⟨e⟩ := nonempty_cone_iso_of_homotopic (u := u) (u' := u')
    ((functor_map_eq_iff _ _).1 hu'.symm)
  have hs : sM ≫ u' = (sM ≫ u ≫ rN) ≫ sN := by
    simp only [u', Category.assoc, reassoc_of% hM]
  have hr : rM ≫ (sM ≫ u ≫ rN) = u' ≫ rN := by
    simp only [u', Category.assoc, hN, Category.comp_id]
  let Φ : cone (sM ≫ u ≫ rN) ⟶ cone u' := coneMap sM sN hs
  let Ψ : cone u' ⟶ cone (sM ≫ u ≫ rN) := coneMap rM rN hr
  have hΦΨ : Φ ≫ Ψ = 𝟙 _ := by
    refine hom_ext fun x => Prod.ext ?_ (funext fun i => ?_)
    · exact congrArg (fun q : N₀ ⟶ N₀ => q.toLinearMap x.1) hN
    · exact congrArg (fun q : M₀ ⟶ M₀ => q.toLinearMap (x.2 i)) hM
  refine ⟨(toHomotopy A).mapIso e ≪≫ ⟨(toHomotopy A).map Ψ, (toHomotopy A).map Φ, ?_,
    by rw [← Functor.map_comp, hΦΨ]; exact (toHomotopy A).map_id _⟩⟩
  have idem : ∀ {X X₀ : Mod A} {r : X ⟶ X₀} {s : X₀ ⟶ X}, s ≫ r = 𝟙 X₀ →
      (𝟙 X - r ≫ s) ≫ (𝟙 X - r ≫ s) = 𝟙 X - r ≫ s := fun {X X₀ r s} h => by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc, reassoc_of% h]
    abel
  have null : ∀ {X : Mod A} {e : X ⟶ X}, (toHomotopy A).map e = 𝟙 _ →
      IsNullHomotopic A.carrier (M := X) (N := X) (𝟙 X - e).toLinearMap := fun {X e} h => by
    rw [← (toHomotopy A).map_id] at h
    exact (functor_map_eq_iff _ _).1 h.symm
  obtain ⟨hM₀, hMd, hMl, hMr, hMs⟩ := exists_homotopy_conj (idem hM) (null hM')
  obtain ⟨hN₀, hNd, hNl, hNr, hNs⟩ := exists_homotopy_conj (idem hN) (null hN')
  have h₁ : ∀ m, u'.toLinearMap (hM₀ m) = 0 := fun m => by
    rw [← hMl m]
    change ((𝟙 M - rM ≫ sM) ≫ u').toLinearMap (hM₀ m) = 0
    simp only [u', Preadditive.sub_comp, Category.id_comp, Category.assoc, reassoc_of% hM,
      sub_self, zero_toLinearMap, LinearMap.zero_apply]
  have h₂ : ∀ m, hN₀ (u'.toLinearMap m) = 0 := fun m => by
    rw [← hNr]
    change hN₀ ((u' ≫ (𝟙 N - rN ≫ sN)).toLinearMap m) = 0
    simp only [u', Preadditive.comp_sub, Category.comp_id, Category.assoc, reassoc_of% hN,
      sub_self, zero_toLinearMap, LinearMap.zero_apply, map_zero]
  rw [← Functor.map_comp, ← (toHomotopy A).map_id, functor_map_eq_iff]
  refine IsNullHomotopic.congr (IsNullHomotopic.neg
    (⟨coneComp u' u' hN₀ hM₀, fun e x hx => ?_, fun _ => rfl⟩ :
      IsNullHomotopic A.carrier (M := cone u') (N := cone u')
        (homotopySum (M := cone u') (N := cone u') (coneComp u' u' hN₀ hM₀)))) fun x => ?_
  · rw [sub_eq_add_neg]
    exact coneComp_mem u' u' hNd hMd e hx
  · rw [show homotopySum (M := cone u') (N := cone u') (coneComp u' u' hN₀ hM₀) x =
      ((commA (M := cone u') (N := cone u'))^[p - 1] (coneComp u' u' hN₀ hM₀)) x from
      homotopySum_eq_commA _ x, (commA_iterate_coneComp u' h₁ h₂ _).1]
    refine Prod.ext ?_ (funext fun i => ?_)
    · change -(commA^[p - 1] hN₀ x.1) = sN.toLinearMap (rN.toLinearMap x.1) - x.1
      rw [← homotopySum_eq_commA, hNs]
      exact neg_sub x.1 _
    · change -(commA^[p - 1] hM₀ (x.2 i)) = sM.toLinearMap (rM.toLinearMap (x.2 i)) - x.2 i
      rw [← homotopySum_eq_commA, hMs]
      exact neg_sub (x.2 i) _

end Mod

end PDG
