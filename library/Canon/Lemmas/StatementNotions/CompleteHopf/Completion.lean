import Canon.GoldmanTuraev.Completion

/-!
# Completions for a filtration

A module is the completion of another for a filtration exactly when the filtrations correspond,
the image is dense, only zero lies in every step and every coherent sequence has a limit.  Linear
maps that respect the filtrations extend to completions.

## Main definitions

* `StatementNotions.IsCompletion F G f`: the map `f` is the canonical map to the completion.

## Main results

* `StatementNotions.IsCompletion.mem_iff`, `StatementNotions.IsCompletion.exists_sub_mem`,
  `StatementNotions.IsCompletion.eq_zero`, `StatementNotions.IsCompletion.exists_limit`
* `StatementNotions.isCompletion_of_forall`
* `StatementNotions.isCompletion_id_iff`
* `StatementNotions.IsCompletion.exists_extension`
* `StatementNotions.isCompletion_discrete`
-/

noncomputable section

namespace StatementNotions

open GoldmanTuraev

variable {k M N P : Type*} [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup P] [Module k P] {F : ℕ → Submodule k M} {G : ℕ → Submodule k N}
  {K : ℕ → Submodule k P} {f : M →ₗ[k] N}

variable (F G f) in
/-- The map `f` makes `N`, filtered by the submodules `G m`, the completion of `M` for the
filtration `F`: it is the canonical map after an identification of `N` with `lim M ⧸ F m` under
which the filtrations correspond. -/
def IsCompletion : Prop :=
  ∃ e : N ≃ₗ[k] filtrationCompletion F, (∀ x, e (f x) = filtrationCompletion.of F x) ∧
    ∀ m, (G m).map e.toLinearMap = filtrationCompletion.filtration F m

namespace IsCompletion

/-- The residue of an element of a completion is that of any element of the module near to it. -/
theorem exists_equiv (h : IsCompletion F G f) :
    ∃ e : N ≃ₗ[k] filtrationCompletion F, ∀ (m : ℕ) (z : N) (x : M),
      (e z).1 m = (F m).mkQ x ↔ z - f x ∈ G m := by
  obtain ⟨e, he, hG⟩ := h
  refine ⟨e, fun m z x => ?_⟩
  have h1 : z - f x ∈ G m ↔ e (z - f x) ∈ filtrationCompletion.filtration F m := by
    rw [← hG m]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨y, hy, hyz⟩ => e.injective hyz ▸ hy⟩
  rw [h1, map_sub, he]
  exact sub_eq_zero.symm

/-- The filtration of a completion restricts to that of the module. -/
theorem mem_iff (h : IsCompletion F G f) {m : ℕ} {x : M} : f x ∈ G m ↔ x ∈ F m := by
  obtain ⟨e, he⟩ := h.exists_equiv
  have h0 := he m 0 x
  rw [map_zero, zero_sub, Submodule.neg_mem_iff] at h0
  rw [← h0]
  exact eq_comm.trans (Submodule.Quotient.mk_eq_zero _)

/-- The module is dense in its completion. -/
theorem exists_sub_mem (h : IsCompletion F G f) (m : ℕ) (z : N) : ∃ x, z - f x ∈ G m := by
  obtain ⟨e, he⟩ := h.exists_equiv
  obtain ⟨x, hx⟩ := (F m).mkQ_surjective ((e z).1 m)
  exact ⟨x, (he m z x).1 hx.symm⟩

/-- A completion is separated. -/
theorem eq_zero (h : IsCompletion F G f) {z : N} (hz : ∀ m, z ∈ G m) : z = 0 := by
  obtain ⟨e, he⟩ := h.exists_equiv
  refine (map_eq_zero_iff e e.injective).1 (Subtype.ext (funext fun m => ?_))
  rw [(he m z 0).2 (by rw [map_zero, sub_zero]; exact hz m), map_zero]
  rfl

/-- Every coherent sequence has a limit in the completion. -/
theorem exists_limit (h : IsCompletion F G f) {a : ℕ → M}
    (ha : ∀ m m', m ≤ m' → a m' - a m ∈ F m) : ∃ z, ∀ m, z - f (a m) ∈ G m := by
  obtain ⟨e, he⟩ := h.exists_equiv
  let s : filtrationCompletion F := ⟨fun m => (F m).mkQ (a m), fun m m' =>
    ⟨a (max m m'), (Submodule.Quotient.eq _).2 (ha m _ (le_max_left _ _)),
      (Submodule.Quotient.eq _).2 (ha m' _ (le_max_right _ _))⟩⟩
  exact ⟨e.symm s, fun m => (he m _ _).1 (by rw [e.apply_symm_apply])⟩

/-- The filtration of the completion for a decreasing filtration is decreasing. -/
theorem antitone (h : IsCompletion F G f) (hF : Antitone F) : Antitone G := fun m m' hm z hz => by
  obtain ⟨e, he⟩ := h.exists_equiv
  have h0 := he m z 0
  rw [map_zero, map_zero, sub_zero] at h0
  obtain ⟨a, ha, ha'⟩ := (e z).2 m m'
  have h1 := (he m' z 0).2 (by rw [map_zero, sub_zero]; exact hz)
  rw [← ha', map_zero] at h1
  rw [← h0, ← ha]
  exact (Submodule.Quotient.mk_eq_zero _).2 (hF hm ((Submodule.Quotient.mk_eq_zero _).1 h1))

/-- If the step `0` of a filtration is everything, so is that of the completion. -/
theorem zero_eq_top (h : IsCompletion F G f) (hF : F 0 = ⊤) : G 0 = ⊤ :=
  top_le_iff.1 fun z _ => by
    obtain ⟨x, hx⟩ := h.exists_sub_mem 0 z
    have h1 := add_mem hx (h.mem_iff.2 (hF ▸ Submodule.mem_top : x ∈ F 0))
    rwa [sub_add_cancel] at h1

end IsCompletion

/-- A module in which the image of another is dense, with the filtrations corresponding, separated
and containing the limits of coherent sequences, is the completion. -/
theorem isCompletion_of_forall (hF : Antitone F) (hG : Antitone G)
    (h1 : ∀ m x, f x ∈ G m ↔ x ∈ F m) (h2 : ∀ m z, ∃ x, z - f x ∈ G m)
    (h3 : ∀ z, (∀ m, z ∈ G m) → z = 0)
    (h4 : ∀ a : ℕ → M, (∀ m m', m ≤ m' → a m' - a m ∈ F m) → ∃ z, ∀ m, z - f (a m) ∈ G m) :
    IsCompletion F G f := by
  have hle : ∀ m, F m ≤ (G m).comap f := fun m x hx => (h1 m x).2 hx
  have hbij : ∀ m, Function.Bijective ((F m).mapQ (G m) f (hle m)) := fun m => by
    refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun q => ?_⟩
    · obtain ⟨x, rfl⟩ := (F m).mkQ_surjective q
      exact (Submodule.Quotient.mk_eq_zero _).2
        ((h1 m x).1 ((Submodule.Quotient.mk_eq_zero (G m)).1 hq))
    · obtain ⟨z, rfl⟩ := (G m).mkQ_surjective q
      obtain ⟨x, hx⟩ := h2 m z
      exact ⟨(F m).mkQ x, ((Submodule.Quotient.eq (G m)).2 hx).symm⟩
  let c : ∀ m, N →ₗ[k] M ⧸ F m := fun m =>
    (LinearEquiv.ofBijective _ (hbij m)).symm.toLinearMap ∘ₗ (G m).mkQ
  have hc : ∀ m z x, c m z = (F m).mkQ x ↔ z - f x ∈ G m := fun m z x => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
    exact Submodule.Quotient.eq (G m)
  let E : N →ₗ[k] filtrationCompletion F :=
    (LinearMap.pi c).codRestrict _ fun z m m' => by
      obtain ⟨x, hx⟩ := h2 (max m m') z
      exact ⟨x, ((hc m z x).2 (hG (le_max_left _ _) hx)).symm,
        ((hc m' z x).2 (hG (le_max_right _ _) hx)).symm⟩
  have hE : Function.Bijective E := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => h3 z fun m => ?_, fun s => ?_⟩
    · have h := (hc m z 0).1 ((congrFun (congrArg Subtype.val hz) m).trans (map_zero _).symm)
      rwa [map_zero, sub_zero] at h
    · choose a ha using fun m => (F m).mkQ_surjective (s.1 m)
      obtain ⟨z, hz⟩ := h4 a fun m m' hm => by
        obtain ⟨b, hb, hb'⟩ := s.2 m m'
        have h5 := (Submodule.Quotient.eq (F m)).1 (hb.trans (ha m).symm)
        have h6 := hF hm ((Submodule.Quotient.eq (F m')).1 (hb'.trans (ha m').symm))
        have h7 := sub_mem h5 h6
        rwa [sub_sub_sub_cancel_left] at h7
      exact ⟨z, Subtype.ext (funext fun m => ((hc m z _).2 (hz m)).trans (ha m))⟩
  refine ⟨LinearEquiv.ofBijective E hE, fun x => Subtype.ext (funext fun m => (hc m _ x).2 (by
    rw [sub_self]; exact zero_mem _)), fun m => ?_⟩
  ext s
  obtain ⟨z, rfl⟩ := hE.2 s
  have hz : E z ∈ filtrationCompletion.filtration F m ↔ z ∈ G m := by
    have h := hc m z 0
    rw [map_zero, map_zero, sub_zero] at h
    exact h
  rw [hz]
  exact ⟨fun ⟨w, hw, hwz⟩ => hE.1 hwz ▸ hw, fun h => ⟨z, h, rfl⟩⟩

/-- A filtered module through which the map to a completion factors, with dense image, has the same
completion. -/
theorem IsCompletion.of_comp (h : IsCompletion F G f) {g : P →ₗ[k] N} {j : M →ₗ[k] P}
    (hj : ∀ x, g (j x) = f x) (hF : Antitone F) (hK : Antitone K) (h1 : ∀ m, F m ≤ (K m).comap j)
    (h2 : ∀ m y, ∃ x, y - j x ∈ K m) (h3 : ∀ m, K m ≤ (G m).comap g) : IsCompletion K G g := by
  refine isCompletion_of_forall hK (h.antitone hF) (fun m y => ⟨fun hy => ?_, fun hy => h3 m hy⟩)
    (fun m z => ?_) (fun z hz => h.eq_zero hz) fun a ha => ?_
  · obtain ⟨x, hx⟩ := h2 m y
    have h4 := sub_mem hy (h3 m hx)
    rw [← map_sub, sub_sub_cancel, hj, h.mem_iff] at h4
    have h5 := add_mem (Submodule.mem_comap.1 (h1 m h4)) hx
    rwa [add_sub_cancel] at h5
  · obtain ⟨x, hx⟩ := h.exists_sub_mem m z
    exact ⟨j x, by rwa [hj]⟩
  · choose x hx using fun m => h2 m (a m)
    have hx' : ∀ m m', m ≤ m' → x m' - x m ∈ F m := fun m m' hm => by
      have h4 := h3 m (sub_mem (add_mem (ha m m' hm) (hx m)) (hK hm (hx m')))
      rw [sub_add_sub_cancel, sub_sub_sub_cancel_left, Submodule.mem_comap, map_sub, hj, hj,
        ← map_sub] at h4
      exact h.mem_iff.1 h4
    obtain ⟨z, hz⟩ := h.exists_limit hx'
    refine ⟨z, fun m => ?_⟩
    have h4 := sub_mem (hz m) (h3 m (hx m))
    rwa [map_sub, hj, sub_sub_sub_cancel_right] at h4

/-- A completion is complete. -/
theorem IsCompletion.isCompletion_id (h : IsCompletion F G f) (hF : Antitone F) :
    IsCompletion G G LinearMap.id :=
  h.of_comp (j := f) (fun _ => rfl) hF (h.antitone hF) (fun _ _ hx => h.mem_iff.2 hx)
    h.exists_sub_mem fun m => (Submodule.comap_id (G m)).ge

/-- A dense filtered submodule has the same completion. -/
theorem IsCompletion.comp (h : IsCompletion F G f) (hF : Antitone F) (hK : Antitone K)
    {j : P →ₗ[k] M} {g : P →ₗ[k] N} (hg : ∀ x, g x = f (j x)) (h1 : ∀ m x, j x ∈ F m ↔ x ∈ K m)
    (h2 : ∀ m x, ∃ y, x - j y ∈ F m) : IsCompletion K G g := by
  refine isCompletion_of_forall hK (h.antitone hF) (fun m x => ?_) (fun m z => ?_)
    (fun z hz => h.eq_zero hz) fun a ha => ?_
  · rw [hg, h.mem_iff, h1]
  · obtain ⟨x, hx⟩ := h.exists_sub_mem m z
    obtain ⟨y, hy⟩ := h2 m x
    refine ⟨y, ?_⟩
    have h3 := add_mem hx (h.mem_iff.2 hy)
    rwa [map_sub, sub_add_sub_cancel, ← hg] at h3
  · obtain ⟨z, hz⟩ := h.exists_limit (a := fun m => j (a m)) fun m m' hm => by
      rw [← map_sub, h1]
      exact ha m m' hm
    exact ⟨z, fun m => (hg (a m)).symm ▸ hz m⟩

/-- A linear map that respects the filtrations and vanishes on the module vanishes on its
completion. -/
theorem IsCompletion.eq_zero_of_forall (h : IsCompletion F G f) (g : N →ₗ[k] P)
    (hg : ∀ m, G m ≤ (K m).comap g) (hK : ∀ z, (∀ m, z ∈ K m) → z = 0) (h0 : ∀ x, g (f x) = 0)
    (z : N) : g z = 0 :=
  hK _ fun m => by
    obtain ⟨x, hx⟩ := h.exists_sub_mem m z
    have h1 := hg m hx
    rwa [Submodule.mem_comap, map_sub, h0, sub_zero] at h1

/-- A filtered module is its own completion exactly when the canonical map is bijective. -/
theorem isCompletion_id_iff :
    IsCompletion F F LinearMap.id ↔ Function.Bijective (filtrationCompletion.of F) := by
  constructor
  · rintro ⟨e, he, -⟩
    rw [show ⇑(filtrationCompletion.of F) = e from funext fun x => (he x).symm]
    exact e.bijective
  · intro h
    refine ⟨LinearEquiv.ofBijective _ h, fun _ => rfl, fun m => ?_⟩
    ext s
    obtain ⟨x, rfl⟩ := h.2 s
    refine Iff.trans ⟨fun ⟨w, hw, hwx⟩ => h.1 hwx ▸ hw, fun hx => ⟨x, hx, rfl⟩⟩ ?_
    exact (Submodule.Quotient.mk_eq_zero (F m)).symm

/-- Linear maps that respect the filtrations extend to completions. -/
theorem IsCompletion.exists_extension (h : IsCompletion F G f)
    (hK : IsCompletion K K LinearMap.id) (g : M →ₗ[k] P) (hg : ∀ m, F m ≤ (K m).comap g) :
    ∃ g' : N →ₗ[k] P, (∀ x, g' (f x) = g x) ∧ ∀ m, G m ≤ (K m).comap g' := by
  obtain ⟨e, he, hG⟩ := h
  obtain ⟨e', he', hK'⟩ := hK
  let T : filtrationCompletion F →ₗ[k] filtrationCompletion K :=
    (LinearMap.pi fun m => (F m).mapQ (K m) g (hg m) ∘ₗ LinearMap.proj m ∘ₗ
      (filtrationCompletion F).subtype).codRestrict _ fun s m m' => by
        obtain ⟨a, ha, ha'⟩ := s.2 m m'
        exact ⟨g a, congrArg ((F m).mapQ (K m) g (hg m)) ha,
          congrArg ((F m').mapQ (K m') g (hg m')) ha'⟩
  refine ⟨e'.symm.toLinearMap ∘ₗ T ∘ₗ e.toLinearMap, fun x => ?_, fun m z hz => ?_⟩
  · change e'.symm (T (e (f x))) = g x
    rw [he, LinearEquiv.symm_apply_eq]
    exact (he' (g x)).symm
  · change e'.symm (T (e z)) ∈ K m
    have h1 : e z ∈ filtrationCompletion.filtration F m := by
      rw [← hG m]
      exact ⟨z, hz, rfl⟩
    have h2 : T (e z) ∈ filtrationCompletion.filtration K m :=
      (congrArg ((F m).mapQ (K m) g (hg m)) h1).trans (map_zero _)
    rw [← hK' m] at h2
    obtain ⟨w, hw, hwz⟩ := h2
    rw [← hwz]
    simpa using hw

/-- The discrete filtration decreases. -/
theorem antitone_discrete : Antitone fun m => if m = 0 then ⊤ else (⊥ : Submodule k M) :=
  fun m m' h => by
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact bot_le
    · exact le_rfl

/-- A bijective map is the completion for the discrete filtrations. -/
theorem isCompletion_discrete {f : M →ₗ[k] N} (hf : Function.Bijective f) :
    IsCompletion (fun m => if m = 0 then ⊤ else (⊥ : Submodule k M))
      (fun m => if m = 0 then ⊤ else (⊥ : Submodule k N)) f := by
  refine isCompletion_of_forall antitone_discrete antitone_discrete (fun m x => ?_) (fun m z => ?_)
    (fun z hz => by simpa using hz 1) fun a ha => ⟨f (a 1), fun m => ?_⟩
  · split_ifs
    · exact Iff.rfl
    · exact map_eq_zero_iff f hf.1
  · obtain ⟨x, rfl⟩ := hf.2 z
    exact ⟨x, by rw [sub_self]; exact zero_mem _⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h := ha 1 m hm
      rw [if_neg one_ne_zero, Submodule.mem_bot, sub_eq_zero] at h
      rw [← h, sub_self]
      exact zero_mem _

end StatementNotions
