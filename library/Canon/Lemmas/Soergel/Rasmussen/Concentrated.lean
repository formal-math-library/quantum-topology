import Canon.Lemmas.Soergel.Rasmussen.Complex

/-!
# Concentration of the homology of Hochschild homology

For two families `θ`, `π` of endomorphisms of a module, indexed by `Fin n`, the contraction with
`θ` and the exterior multiplication by `π` act on the families of elements indexed by the sets
of indices. `Soergel.KoszulConcentrated θ π` says that the homology of the homology of the
contraction, for the maps induced by the exterior multiplication, vanishes below the top
exterior degree `n`; for the operators `θ_i = x_i ⊗ 1 - 1 ⊗ x_i` and `π_i` of a complex of
bimodules this is `Soergel.BimoduleComplex.IsConcentrated`. The property passes to retracts and
to products, and the file contains the restriction `Soergel.cardComp` of a family to the sets of
a given cardinality and the values of an exterior product on the sets with and without the
last index.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {V W : Type} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The homology of the homology of the contraction with `θ`, for the maps induced by the
exterior multiplication by `π`, vanishes below the top exterior degree: a cycle `x` of the
contraction supported on the sets of `c < n` indices whose exterior product with `π` is a
boundary of the contraction is the sum of the exterior product of a cycle and of a boundary. -/
def KoszulConcentrated (θ π : Fin n → V →ₗ[k] V) : Prop :=
  ∀ c : ℕ, c < n → ∀ x : Finset (Fin n) → V, (∀ I, I.card ≠ c → x I = 0) →
    koszulDiff θ x = 0 → koszulWedge π x ∈ LinearMap.range (koszulDiff θ) →
    ∃ y u : Finset (Fin n) → V, koszulDiff θ y = 0 ∧ x = koszulWedge π y + koszulDiff θ u

/-- A complex of bimodules is concentrated for the exponent `N + 1`: the homology of its
Hochschild homology, for the maps induced by the exterior multiplication by the operators
`π_i`, vanishes below the top Hochschild degree. The differential and the gradings of the
complex play no role. -/
def BimoduleComplex.IsConcentrated (M : BimoduleComplex k n) (N : ℕ) : Prop :=
  KoszulConcentrated M.theta (M.arcOp N)

/-- Concentration in terms of the operators on the Koszul chains of the complex. -/
theorem BimoduleComplex.isConcentrated_iff (M : BimoduleComplex k n) (N : ℕ) :
    M.IsConcentrated N ↔ ∀ c : ℕ, c < n → ∀ x : Finset (Fin n) → M.carrier,
      (∀ I, I.card ≠ c → x I = 0) → M.hochschildDiff x = 0 →
      M.dMinus N x ∈ LinearMap.range M.hochschildDiff →
      ∃ y u : Finset (Fin n) → M.carrier,
        M.hochschildDiff y = 0 ∧ x = M.dMinus N y + M.hochschildDiff u :=
  Iff.rfl

/-- Concentration passes to a retract: if `ρ ∘ ι = 1` for linear maps `ι : V → W` and
`ρ : W → V` that intertwine the two families of operators, and `W` is concentrated, then so is
`V`. -/
theorem KoszulConcentrated.of_retract {θ π : Fin n → V →ₗ[k] V} {θ' π' : Fin n → W →ₗ[k] W}
    (h : KoszulConcentrated θ' π') (ι : V →ₗ[k] W) (ρ : W →ₗ[k] V) (hρι : ∀ v, ρ (ι v) = v)
    (hιθ : ∀ i v, ι (θ i v) = θ' i (ι v)) (hιπ : ∀ i v, ι (π i v) = π' i (ι v))
    (hρθ : ∀ i w, ρ (θ' i w) = θ i (ρ w)) (hρπ : ∀ i w, ρ (π' i w) = π i (ρ w)) :
    KoszulConcentrated θ π := by
  intro c hc x hx hd hw
  obtain ⟨w, hw⟩ := hw
  have h1 : koszulDiff θ' (fun I => ι (x I)) = 0 := by
    funext J
    rw [koszulDiff_comp θ θ' ι hιθ x J, hd]
    exact map_zero ι
  have h2 : koszulWedge π' (fun I => ι (x I)) ∈ LinearMap.range (koszulDiff θ') := by
    refine ⟨fun I => ι (w I), ?_⟩
    funext J
    rw [koszulDiff_comp θ θ' ι hιθ w J, hw]
    exact (congrFun (koszulWedge_compLeft_of_comm π π' ι hιπ x) J).symm
  obtain ⟨y, u, hy, hxy⟩ := h c hc (fun I => ι (x I))
    (fun I hI => by rw [hx I hI, map_zero]) h1 h2
  refine ⟨fun I => ρ (y I), fun I => ρ (u I), ?_, ?_⟩
  · funext J
    rw [koszulDiff_comp θ' θ ρ hρθ y J, hy]
    exact map_zero ρ
  · funext J
    have h3 := congrArg ρ (congrFun hxy J)
    rw [hρι, Pi.add_apply, map_add] at h3
    rw [h3, Pi.add_apply, koszulDiff_comp θ' θ ρ hρθ u J]
    congr 1
    exact (congrFun (koszulWedge_compLeft_of_comm π' π ρ hρπ y) J).symm

/-- Concentration passes to products. -/
theorem KoszulConcentrated.prod {θ π : Fin n → V →ₗ[k] V} {θ' π' : Fin n → W →ₗ[k] W}
    (h : KoszulConcentrated θ π) (h' : KoszulConcentrated θ' π') :
    KoszulConcentrated (fun i => (θ i).prodMap (θ' i)) (fun i => (π i).prodMap (π' i)) := by
  intro c hc x hx hd hw
  obtain ⟨w, hw⟩ := hw
  have hθ1 : ∀ i (v : V × W), (LinearMap.fst k V W) ((θ i).prodMap (θ' i) v) =
      θ i (LinearMap.fst k V W v) := fun i v => rfl
  have hθ2 : ∀ i (v : V × W), (LinearMap.snd k V W) ((θ i).prodMap (θ' i) v) =
      θ' i (LinearMap.snd k V W v) := fun i v => rfl
  have hπ1 : ∀ i (v : V × W), (LinearMap.fst k V W) ((π i).prodMap (π' i) v) =
      π i (LinearMap.fst k V W v) := fun i v => rfl
  have hπ2 : ∀ i (v : V × W), (LinearMap.snd k V W) ((π i).prodMap (π' i) v) =
      π' i (LinearMap.snd k V W v) := fun i v => rfl
  have key : ∀ (f : Finset (Fin n) → V × W) (J : Finset (Fin n)),
      koszulDiff (fun i => (θ i).prodMap (θ' i)) f J =
        (koszulDiff θ (fun I => (f I).1) J, koszulDiff θ' (fun I => (f I).2) J) := by
    intro f J
    refine Prod.ext ?_ ?_
    · exact (koszulDiff_comp _ θ (LinearMap.fst k V W) hθ1 f J).symm
    · exact (koszulDiff_comp _ θ' (LinearMap.snd k V W) hθ2 f J).symm
  have keyw : ∀ (f : Finset (Fin n) → V × W) (J : Finset (Fin n)),
      koszulWedge (fun i => (π i).prodMap (π' i)) f J =
        (koszulWedge π (fun I => (f I).1) J, koszulWedge π' (fun I => (f I).2) J) := by
    intro f J
    refine Prod.ext ?_ ?_
    · exact (congrFun (koszulWedge_compLeft_of_comm _ π (LinearMap.fst k V W) hπ1 f) J).symm
    · exact (congrFun (koszulWedge_compLeft_of_comm _ π' (LinearMap.snd k V W) hπ2 f) J).symm
  obtain ⟨y₁, u₁, hy₁, hx₁⟩ := h c hc (fun I => (x I).1)
    (fun I hI => by rw [hx I hI]; rfl)
    (funext fun J => by
      have := congrArg Prod.fst (congrFun hd J)
      rw [key] at this
      exact this)
    ⟨fun I => (w I).1, funext fun J => by
      have := congrArg Prod.fst (congrFun hw J)
      rw [key, keyw] at this
      exact this⟩
  obtain ⟨y₂, u₂, hy₂, hx₂⟩ := h' c hc (fun I => (x I).2)
    (fun I hI => by rw [hx I hI]; rfl)
    (funext fun J => by
      have := congrArg Prod.snd (congrFun hd J)
      rw [key] at this
      exact this)
    ⟨fun I => (w I).2, funext fun J => by
      have := congrArg Prod.snd (congrFun hw J)
      rw [key, keyw] at this
      exact this⟩
  refine ⟨fun I => (y₁ I, y₂ I), fun I => (u₁ I, u₂ I), ?_, ?_⟩
  · funext J
    rw [key]
    exact Prod.ext (congrFun hy₁ J) (congrFun hy₂ J)
  · funext J
    rw [Pi.add_apply, key, keyw]
    exact Prod.ext (congrFun hx₁ J) (congrFun hx₂ J)

/-! ### The restriction to the sets of a given cardinality -/

/-- The restriction of a family indexed by the sets of indices to the sets of `c` indices. -/
def cardComp (k : Type) [CommRing k] {n : ℕ} (V : Type) [AddCommGroup V] [Module k V] (c : ℕ) :
    (Finset (Fin n) → V) →ₗ[k] (Finset (Fin n) → V) :=
  LinearMap.pi fun I => if I.card = c then LinearMap.proj I else 0

theorem cardComp_apply (c : ℕ) (f : Finset (Fin n) → V) (I : Finset (Fin n)) :
    cardComp k V c f I = if I.card = c then f I else 0 := by
  unfold cardComp
  split_ifs with h <;> simp [h]

/-- A family supported on the sets of `c` indices is its own restriction to these sets. -/
theorem cardComp_eq_self {c : ℕ} {f : Finset (Fin n) → V} (hf : ∀ I, I.card ≠ c → f I = 0) :
    cardComp k V c f = f := by
  funext I
  rw [cardComp_apply]
  split_ifs with h
  · rfl
  · exact (hf I h).symm

/-- The restriction to the sets of `c` indices vanishes on the other sets. -/
theorem cardComp_apply_of_ne {c : ℕ} (f : Finset (Fin n) → V) {I : Finset (Fin n)}
    (h : I.card ≠ c) : cardComp k V c f I = 0 := by
  rw [cardComp_apply, if_neg h]

/-- The contraction lowers the cardinality of the sets by one. -/
theorem cardComp_koszulDiff (θ : Fin n → V →ₗ[k] V) (c : ℕ) (f : Finset (Fin n) → V) :
    cardComp k V c (koszulDiff θ f) = koszulDiff θ (cardComp k V (c + 1) f) := by
  funext J
  rw [cardComp_apply, koszulDiff_apply, koszulDiff_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [cardComp_apply, if_pos (by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi), h])]
  · refine (Finset.sum_eq_zero fun i hi => ?_).symm
    rw [cardComp_apply, if_neg (by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
      omega), map_zero, smul_zero]

/-- The exterior multiplication raises the cardinality of the sets by one. -/
theorem cardComp_koszulWedge (π : Fin n → V →ₗ[k] V) (c : ℕ) (f : Finset (Fin n) → V) :
    cardComp k V (c + 1) (koszulWedge π f) = koszulWedge π (cardComp k V c f) := by
  funext I
  rw [cardComp_apply, koszulWedge_apply, koszulWedge_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [cardComp_apply, if_pos (by
      rw [Finset.card_erase_of_mem hi, h]
      rfl)]
  · refine (Finset.sum_eq_zero fun i hi => ?_).symm
    rw [cardComp_apply, if_neg (by
      rw [Finset.card_erase_of_mem hi]
      have : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
      omega), map_zero, smul_zero]

/-- An exterior product has no component on the empty set. -/
theorem cardComp_zero_koszulWedge (π : Fin n → V →ₗ[k] V) (f : Finset (Fin n) → V) :
    cardComp k V 0 (koszulWedge π f) = 0 := by
  funext I
  rw [cardComp_apply, koszulWedge_apply]
  split_ifs with h
  · rw [Finset.card_eq_zero.mp h, Finset.sum_empty]
    rfl
  · rfl

/-- A linear map applied to every member of a family commutes with the restriction to the sets
of `c` indices. -/
theorem cardComp_compLeft (g : V →ₗ[k] W) (c : ℕ) (f : Finset (Fin n) → V) :
    cardComp k W c (fun I => g (f I)) = fun I => g (cardComp k V c f I) := by
  funext I
  rw [cardComp_apply, cardComp_apply]
  split_ifs with h
  · rfl
  · exact (map_zero g).symm

/-! ### Exterior products on the sets with and without the last index -/

/-- The exterior product on a set of indices without the last index. -/
theorem koszulWedge_up (π : Fin (n + 1) → V →ₗ[k] V) (f : Finset (Fin (n + 1)) → V)
    (J : Finset (Fin n)) :
    koszulWedge π f (up J) = koszulWedge (fun i => π i.castSucc) (fun J' => f (up J')) J := by
  rw [koszulWedge_apply, koszulWedge_apply, up, Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj => ?_
  show koszulSign (up J) j.castSucc • π j.castSucc (f ((up J).erase j.castSucc)) = _
  have h1 : (up J).erase j.castSucc = up (J.erase j) := by
    rw [up, up, Finset.map_erase]
    rfl
  have h2 : koszulSign (up J) j.castSucc = koszulSign J j := by
    rw [koszulSign, koszulSign, card_filter_lt_castSucc_up]
  rw [h1, h2]

/-- The exterior product on a set of indices with the last index. -/
theorem koszulWedge_upLast (π : Fin (n + 1) → V →ₗ[k] V) (f : Finset (Fin (n + 1)) → V)
    (J : Finset (Fin n)) :
    koszulWedge π f (upLast J) =
      koszulWedge (fun i => π i.castSucc) (fun J' => f (upLast J')) J +
        ((-1 : ℤ) ^ J.card) • π (Fin.last n) (f (up J)) := by
  rw [koszulWedge_apply, koszulWedge_apply, upLast, Finset.sum_insert (last_notMem_up J),
    add_comm]
  congr 1
  · rw [up, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj => ?_
    show koszulSign (upLast J) j.castSucc • π j.castSucc (f ((upLast J).erase j.castSucc)) = _
    have h1 : (upLast J).erase j.castSucc = upLast (J.erase j) := by
      rw [upLast, upLast, Finset.erase_insert_of_ne (Fin.castSucc_ne_last j).symm, up, up,
        Finset.map_erase]
      rfl
    have h2 : koszulSign (upLast J) j.castSucc = koszulSign J j := by
      rw [koszulSign, koszulSign, card_filter_lt_castSucc_upLast]
    rw [h1, h2]
  · show koszulSign (upLast J) (Fin.last n) • π (Fin.last n) (f ((upLast J).erase (Fin.last n))) = _
    have h1 : (upLast J).erase (Fin.last n) = up J := by
      rw [upLast, Finset.erase_insert (last_notMem_up J)]
    have h2 : koszulSign (upLast J) (Fin.last n) = (-1 : ℤ) ^ J.card := by
      rw [koszulSign, filter_lt_last_upLast, card_up]
    rw [h1, h2]

end Soergel
