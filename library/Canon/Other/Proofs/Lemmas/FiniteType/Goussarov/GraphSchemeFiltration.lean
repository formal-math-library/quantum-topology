import Canon.Other.Proofs.FiniteType.ThreeManifold.GraphFiltration
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeryLinkUnique
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgeryCombine

/-!
# Schemes of claspers of degree one in the filtration by graph schemes

An alternating sum over a scheme of `d` claspers of degree one lies in every step up to `d`: it is
the difference of two such sums with one member fewer, one of them in the result of surgery on the
member left out. If surgery on every proper subfamily of `n` such claspers gives the manifold
back, the sum for the whole family is, up to sign, the difference of the manifold and of the
result of surgery on all of them, which is then also the result of one surgery of degree one.

## Main results

* `Canon.schemeSum_mem_graphSchemeFiltration`
* `Canon.isFramedSurgery_self_of_split`
* `Canon.isYSurgery_one_of_split`
* `Canon.single_sub_single_mem_graphSchemeFiltration_of_split`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

section Links

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {ι κ : Type*} {τ : ι → Circle × ℂ → M}

/-- Surgery on a link without components gives the manifold back. -/
theorem isFramedSurgery_self_of_isEmpty [IsEmpty ι] (τ : ι → Circle × ℂ → M) :
    IsFramedSurgery o o τ :=
  ⟨isEmptyElim, id, ⟨⟨isEmptyElim, fun i => isEmptyElim i, inferInstance⟩, isEmptyElim,
    isEmptyElim, fun i => isEmptyElim i, contMDiffOn_id, injOn_id _, by simp,
    fun p _ => isOrientationPreserving_id o p, isEmptyElim,
    fun p _ h => absurd h (not_isBoundaryPoint p)⟩⟩

/-- Some of the components of a framed link form a framed link. -/
theorem IsFramedLinkTubes.comp_injective (h : IsFramedLinkTubes o τ) {f : κ → ι}
    (hf : Function.Injective f) : IsFramedLinkTubes o (τ ∘ f) :=
  ⟨fun c => h.tube (f c), fun _ _ hne => h.disjoint (hf.ne hne),
    have := h.finite; Finite.of_injective f hf⟩

end Links

/-- The members of a family over a set and of one further index form the family over the larger
set. -/
theorem exists_sigma_insert_equiv {ι : Type*} [DecidableEq ι] {X : ι → Type*} {β : Type*}
    {S T : Finset ι} {i : ι} (hi : i ∉ T) (hS : S = insert i T) (f : ∀ j, X j → β) :
    ∃ e : (Σ c : T, X c) ⊕ X i ≃ Σ c : S, X c,
      (fun c : Σ c : S, X c => f c.1 c.2) ∘ e = Sum.elim (fun c => f c.1 c.2) (f i) := by
  subst hS
  let F : (Σ c : T, X c) ⊕ X i → Σ c : ↥(insert i T), X c :=
    Sum.elim (fun c => ⟨⟨c.1, Finset.mem_insert_of_mem c.1.2⟩, c.2⟩)
      fun x => ⟨⟨i, Finset.mem_insert_self i T⟩, x⟩
  have hF : Function.Bijective F := by
    refine ⟨?_, fun ⟨⟨j, hj⟩, x⟩ => ?_⟩
    · rintro (⟨⟨j, hj⟩, x⟩ | x) (⟨⟨j', hj'⟩, x'⟩ | x') h <;>
        simp only [F, Sum.elim_inl, Sum.elim_inr, Sigma.mk.injEq, Subtype.mk.injEq] at h
      · obtain ⟨rfl, h⟩ := h
        rw [eq_of_heq h]
      · exact absurd (h.1 ▸ hj) hi
      · exact absurd (h.1 ▸ hj') hi
      · rw [eq_of_heq h.2]
    · by_cases hji : j = i
      · subst hji
        exact ⟨.inr x, rfl⟩
      · exact ⟨.inl ⟨⟨j, (Finset.mem_insert.1 hj).resolve_left hji⟩, x⟩, rfl⟩
  exact ⟨Equiv.ofBijective F hF, funext fun c => by cases c <;> rfl⟩

section Split

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : ManifoldOrientation (𝓡 3) M} {ι : Type*} [Fintype ι] {P : ι → GraphClasper o}
  {ρ : ∀ i, Fin (P i).numEdges × Bool → Circle × ℂ → M}

/-- In a family of claspers, suppose that in every proper subfamily the link of some member is
also the link of a tame clasper off the other members. Then surgery on every proper subfamily
gives the manifold back. -/
theorem isFramedSurgery_self_of_split (hρ : ∀ i, (P i).IsSurgeryLink (ρ i))
    (hlink : IsFramedLinkTubes o fun c : Σ i, Fin (P i).numEdges × Bool => ρ c.1 c.2)
    (hQ : ∀ T : Finset ι, T ≠ Finset.univ → T.Nonempty →
      ∃ i ∈ T, ∃ (Q : GraphClasper o) (e : Fin Q.numEdges × Bool ≃ Fin (P i).numEdges × Bool),
        (∃ ψ, Q.IsTamingMap ψ) ∧ Q.IsSurgeryLink (ρ i ∘ e) ∧
          ∀ j ∈ T, j ≠ i → Disjoint Q.region (P j).region)
    (T : Finset ι) (hT : T ≠ Finset.univ) :
    IsFramedSurgery o o fun c : Σ i : T, Fin (P i).numEdges × Bool => ρ c.1 c.2 := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · have : IsEmpty (Σ i : (∅ : Finset ι), Fin (P i).numEdges × Bool) :=
        ⟨fun c => Finset.notMem_empty _ c.1.2⟩
      exact isFramedSurgery_self_of_isEmpty _
    obtain ⟨i, hi, Q, e, ⟨g, τ, σ', hτ, hg, hfix⟩, hQρ, hQd⟩ := hQ T hT hne
    obtain ⟨σ, ψ, h₁⟩ := ih (T.erase i) (Finset.erase_ssubset hi)
      fun h => Finset.notMem_erase i T (h ▸ Finset.mem_univ i)
    obtain ⟨ε, hε⟩ := exists_sigma_insert_equiv (X := fun j => Fin (P j).numEdges × Bool)
      (Finset.notMem_erase i T) (Finset.insert_erase hi).symm ρ
    set R := fun c : Σ j : ↥(T.erase i), Fin (P j).numEdges × Bool => ρ c.1 c.2
    have hlinkT : IsFramedLinkTubes o (Sum.elim R (ρ i)) :=
      hε ▸ (hlink.comp_injective (Function.Injective.comp
        (g := fun c : Σ j : T, Fin (P j).numEdges × Bool =>
          (⟨c.1, c.2⟩ : Σ j, Fin (P j).numEdges × Bool))
        (fun a b h => by
          obtain ⟨⟨j, hj⟩, x⟩ := a
          obtain ⟨⟨j', hj'⟩, x'⟩ := b
          cases h
          rfl) ε.injective))
    have hout : ∀ c, Disjoint (range (R c)) Q.region := fun c =>
      (hQd _ (Finset.mem_of_mem_erase c.1.2) (Finset.ne_of_mem_erase c.1.2)).symm.mono_left
        (((hρ c.1).2 c.2).1.trans interior_subset)
    have hlinkQ : IsFramedLinkTubes o (Sum.elim τ R) := by
      refine ⟨Sum.rec hτ.1.tube h₁.link.tube, ?_,
        have := hτ.1.finite; have := h₁.link.finite; inferInstance⟩
      have hcross : ∀ a c, Disjoint (range (τ a)) (range (R c)) := fun a c =>
        ((hout c).mono_right ((hτ.2 a).1.trans interior_subset)).symm
      rintro (a | c) (a' | c') hne
      exacts [hτ.1.disjoint fun h => hne (congrArg _ h), hcross a c', (hcross a' c).symm,
        h₁.link.disjoint fun h => hne (congrArg _ h)]
    have hQR : IsFramedSurgery o o (Sum.elim R τ) := by
      convert ((IsFramedSurgery.sum_iff_of_gluing_self hlinkQ hg fun c q =>
        hfix _ (disjoint_left.1 (hout c) (mem_range_self q))).2 ⟨σ, ψ, h₁⟩).reindex
          (Equiv.sumComm _ _) using 1
      funext c
      cases c <;> rfl
    obtain ⟨σ₂, ψ₂, h₂⟩ := hQR
    obtain ⟨φ, hφ⟩ := h₁.sublink h₂
    have hG : Q.region ⊆ (⋃ c, coreCircle (R c))ᶜ := fun p hp hm => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (hout c) (coreCircle_subset_range _ hc) hp
    have h₃ : IsFramedSurgery o o fun x : Fin Q.numEdges × Bool => ψ ∘ ρ i (e x) :=
      ((Q.isSurgeryLink_transport h₁.isOpenPush hG hτ).isFramedSurgery_iff
        (Q.isSurgeryLink_transport h₁.isOpenPush hG hQρ)).1 ⟨_, φ, hφ⟩
    obtain ⟨σ₄, φ₄, h₄⟩ : IsFramedSurgery o o fun x => ψ ∘ ρ i x := by
      simpa [Function.comp_def] using h₃.reindex e.symm
    convert IsFramedSurgery.reindex ⟨_, _, h₁.combine hlinkT h₄⟩ ε.symm using 1
    rw [← hε, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

end Split

variable {M : ClosedOrientedManifold 3}

/-- The alternating sum over a scheme of `d` claspers of degree one lies in every step of the
filtration up to `d`. -/
theorem schemeSum_mem_graphSchemeFiltration {d : ℕ} {N : ClosedOrientedManifold 3}
    (hN : IsYEquivalent 1 M N) {G : Fin d → GraphClasper N.orientation}
    {τ : ∀ i, Fin (G i).numEdges × Bool → Circle × ℂ → N.carrier}
    {P : Finset (Fin d) → {P // IsYEquivalent 1 M P}}
    (hG : ∀ i, (G i).IsConnected ∧ (G i).IsAllowable ∧ (G i).numNodes = 1)
    (hd : Pairwise fun i j => Disjoint (G i).region (G j).region)
    (hτ : ∀ i, (G i).IsSurgeryLink (τ i))
    (hP : ∀ T, IsFramedSurgery N.orientation (P T).1.orientation
      fun c : Σ i : T, Fin (G i).numEdges × Bool => τ c.1 c.2) {m : ℕ} (hm : m ≤ d) :
    ∑ T, Finsupp.single (Quot.mk _ (P T) : YClass M) ((-1) ^ T.card) ∈
      graphSchemeFiltration M m := by
  classical
  induction d generalizing N with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.1 hm
    exact AddSubgroup.subset_closure ⟨N, hN, 0, G, τ, P, fun i => i.elim0, hd, by simp, hτ, hP,
      rfl⟩
  | succ d ih =>
    rcases hm.eq_or_lt with rfl | hlt
    · exact AddSubgroup.subset_closure ⟨N, hN, d + 1, G, τ, P, fun i => ⟨(hG i).1, (hG i).2.1⟩, hd,
        by simp [(hG _).2.2], hτ, hP, rfl⟩
    have hu : (Finset.univ : Finset (Fin (d + 1))) =
        insert 0 (Finset.univ.image (Fin.succEmb d)) := by
      ext i
      induction i using Fin.cases <;> simp
    rw [← Finset.powerset_univ, hu, Finset.sum_powerset_insert (by simp), Finset.powerset_image,
      Finset.sum_image (Finset.image_injective (Fin.succEmb d).injective).injOn,
      Finset.sum_image (Finset.image_injective (Fin.succEmb d).injective).injOn]
    simp only [← Finset.map_eq_image, Finset.powerset_univ, Finset.card_map]
    let E : ∀ S : Finset (Fin d), (Σ c : S, Fin (G c.1.succ).numEdges × Bool) ≃
        Σ c : ↥(S.map (Fin.succEmb d)), Fin (G c).numEdges × Bool := fun S =>
      Equiv.ofBijective (fun c => ⟨⟨c.1.1.succ, Finset.mem_map_of_mem _ c.1.2⟩, c.2⟩)
        ⟨fun ⟨⟨j, hj⟩, x⟩ ⟨⟨j', hj'⟩, x'⟩ h => by
          obtain rfl : j = j' := Fin.succ_injective d (congrArg
            (fun c : Σ c : ↥(S.map (Fin.succEmb d)), Fin (G c).numEdges × Bool => c.1.1) h)
          simpa using h,
        fun ⟨⟨j, hj⟩, x⟩ => by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hj
          exact ⟨⟨⟨k, hk⟩, x⟩, rfl⟩⟩
    refine add_mem (ih hN (G := fun i => G i.succ) (τ := fun i => τ i.succ)
      (P := fun S => P (S.map (Fin.succEmb d))) (fun i => hG i.succ)
      (fun i j hij => hd ((Fin.succ_injective d).ne hij)) (fun i => hτ i.succ)
      (fun S => (hP _).reindex (E S)) (Nat.lt_succ_iff.1 hlt)) ?_
    let e₀ : Fin (G 0).numEdges × Bool ≃
        Σ c : ↥({0} : Finset (Fin (d + 1))), Fin (G c).numEdges × Bool :=
      Equiv.ofBijective (fun x => ⟨⟨0, Finset.mem_singleton_self 0⟩, x⟩)
        ⟨fun x x' h => by simpa using h, fun ⟨⟨j, hj⟩, x⟩ => by
          obtain rfl := Finset.mem_singleton.1 hj
          exact ⟨x, rfl⟩⟩
    obtain ⟨σ₁, ψ, h₁⟩ : IsFramedSurgery N.orientation (P {0}).1.orientation (τ 0) :=
      (hP {0}).reindex e₀
    have hU : ∀ i : Fin d, (G i.succ).region ⊆ (⋃ a, coreCircle (τ 0 a))ᶜ := fun i p hp hm => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (hd (Fin.succ_ne_zero i)) hp
        (interior_subset (((hτ 0).2 a).1 (coreCircle_subset_range _ ha)))
    have key := ih (P {0}).2 (G := fun i => (G i.succ).transport h₁.isOpenPush (hU i))
      (τ := fun i a => ψ ∘ τ i.succ a) (P := fun S => P (insert 0 (S.map (Fin.succEmb d))))
      (fun i => ⟨(G i.succ).isConnected_transport _ _ (hG i.succ).1,
        (G i.succ).isAllowable_transport _ _ (hG i.succ).2.1, (hG i.succ).2.2⟩)
      (fun i j hij => by
        simp only [GraphClasper.transport_region]
        exact Disjoint.image (hd ((Fin.succ_injective d).ne hij)) h₁.injOn (hU i) (hU j))
      (fun i => (G i.succ).isSurgeryLink_transport _ _ (hτ i.succ))
      (fun S => ?_) (Nat.lt_succ_iff.1 hlt)
    · convert! neg_mem key using 1
      refine (Finset.sum_congr rfl fun S _ => ?_).trans (Finset.sum_neg_distrib _)
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, pow_succ, mul_neg_one,
        Finsupp.single_neg]
    obtain ⟨ε, hε⟩ := exists_sigma_insert_equiv (X := fun j => Fin (G j).numEdges × Bool)
      (S := insert 0 (S.map (Fin.succEmb d))) (by simp) rfl τ
    obtain ⟨σ₂, ψ₂, h₂⟩ : IsFramedSurgery N.orientation
        (P (insert 0 (S.map (Fin.succEmb d)))).1.orientation
        (Sum.elim (τ 0) fun c : Σ i : S, Fin (G i.1.succ).numEdges × Bool => τ c.1.1.succ c.2) := by
      convert (hP _).reindex ((Equiv.sumComm _ _).trans
        ((Equiv.sumCongr (E S) (Equiv.refl _)).trans ε)) using 1
      funext c
      obtain a | c := c
      exacts [(congrFun hε (.inr a)).symm, (congrFun hε (.inl (E S c))).symm]
    obtain ⟨φ, hφ⟩ := h₁.sublink h₂
    exact ⟨_, φ, hφ⟩

variable {N N' : ClosedOrientedManifold 3} {n : ℕ} {P : Fin n → GraphClasper N.orientation}
  {ρ : ∀ i, Fin (P i).numEdges × Bool → Circle × ℂ → N.carrier}

/-- If surgery on every proper subfamily of a family of claspers of degree one gives the manifold
back, the result of surgery on the whole family is the result of one surgery of degree one. -/
theorem isYSurgery_one_of_split (hn : 0 < n)
    (hP : ∀ i, (P i).IsConnected ∧ (P i).IsAllowable ∧ (P i).numNodes = 1 ∧
      (P i).IsSurgeryLink (ρ i))
    (hd : Pairwise fun i j => Disjoint (P i).region (P j).region)
    (hN' : IsFramedSurgery N.orientation N'.orientation
      fun c : Σ i, Fin (P i).numEdges × Bool => ρ c.1 c.2)
    (hself : ∀ T : Finset (Fin n), T ≠ Finset.univ → IsFramedSurgery N.orientation N.orientation
      fun c : Σ i : T, Fin (P i).numEdges × Bool => ρ c.1 c.2) :
    IsYSurgery 1 N N' := by
  classical
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨σ, ψ, h₁⟩ := hself (Finset.univ.erase i)
    fun h => Finset.notMem_erase i Finset.univ (h.symm ▸ Finset.mem_univ i)
  obtain ⟨ε, hε⟩ := exists_sigma_insert_equiv (X := fun j => Fin (P j).numEdges × Bool)
    (Finset.notMem_erase i _) (Finset.insert_erase (Finset.mem_univ i)).symm ρ
  obtain ⟨σ₂, ψ₂, h₂⟩ : IsFramedSurgery N.orientation N'.orientation (Sum.elim
      (fun c : Σ j : ↥(Finset.univ.erase i), Fin (P j).numEdges × Bool => ρ c.1 c.2) (ρ i)) :=
    hε ▸ (hN'.reindex (κ := Σ j : ↥(Finset.univ : Finset (Fin n)), Fin (P j).numEdges × Bool)
      ⟨fun c => ⟨c.1, c.2⟩, fun c => ⟨⟨c.1, Finset.mem_univ _⟩, c.2⟩, fun _ => rfl,
        fun _ => rfl⟩).reindex ε
  obtain ⟨φ, hφ⟩ := h₁.sublink h₂
  have hU : (P i).region ⊆ (⋃ c : Σ j : ↥(Finset.univ.erase i), Fin (P j).numEdges × Bool,
      coreCircle (ρ c.1 c.2))ᶜ := fun p hp hm => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hd (Finset.ne_of_mem_erase c.1.2).symm) hp
      (interior_subset (((hP c.1).2.2.2.2 c.2).1 (coreCircle_subset_range _ hc)))
  exact ⟨(P i).transport h₁.isOpenPush hU, (P i).isConnected_transport _ _ (hP i).1,
    (P i).isAllowable_transport _ _ (hP i).2.1, (hP i).2.2.1, _,
    (P i).isSurgeryLink_transport _ _ (hP i).2.2.2, _, φ, hφ⟩

/-- If surgery on every proper subfamily of `n` claspers of degree one gives the manifold back,
the difference of the manifold and of the result of surgery on all of them lies in every step up
to `n`. -/
theorem single_sub_single_mem_graphSchemeFiltration_of_split (hn : 0 < n)
    (hP : ∀ i, (P i).IsConnected ∧ (P i).IsAllowable ∧ (P i).numNodes = 1 ∧
      (P i).IsSurgeryLink (ρ i))
    (hd : Pairwise fun i j => Disjoint (P i).region (P j).region)
    (hN' : IsFramedSurgery N.orientation N'.orientation
      fun c : Σ i, Fin (P i).numEdges × Bool => ρ c.1 c.2)
    (hself : ∀ T : Finset (Fin n), T ≠ Finset.univ → IsFramedSurgery N.orientation N.orientation
      fun c : Σ i : T, Fin (P i).numEdges × Bool => ρ c.1 c.2)
    (h : IsYEquivalent 1 M N) (h' : IsYEquivalent 1 M N') {m : ℕ} (hm : m ≤ n) :
    Finsupp.single (Quot.mk _ ⟨N', h'⟩ : YClass M) (1 : ℤ) -
      Finsupp.single (Quot.mk _ ⟨N, h⟩ : YClass M) 1 ∈ graphSchemeFiltration M m := by
  classical
  let R : Finset (Fin n) → {P // IsYEquivalent 1 M P} := fun T =>
    if T = Finset.univ then ⟨N', h'⟩ else ⟨N, h⟩
  have key : ∑ T, Finsupp.single (Quot.mk _ (R T) : YClass M) ((-1 : ℤ) ^ T.card) ∈
      graphSchemeFiltration M m := by
    refine schemeSum_mem_graphSchemeFiltration h (fun i => ⟨(hP i).1, (hP i).2.1, (hP i).2.2.1⟩)
      hd (fun i => (hP i).2.2.2) (fun T => ?_) hm
    by_cases hT : T = Finset.univ
    · rw [show R T = ⟨N', h'⟩ from if_pos hT]
      subst hT
      exact hN'.reindex
        (κ := Σ j : ↥(Finset.univ : Finset (Fin n)), Fin (P j).numEdges × Bool)
            ⟨fun c => ⟨c.1, c.2⟩, fun c => ⟨⟨c.1, Finset.mem_univ _⟩, c.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    · rw [show R T = ⟨N, h⟩ from if_neg hT]
      exact hself T hT
  have hzero : ∑ T : Finset (Fin n), (-1 : ℤ) ^ T.card = 0 := by
    rw [← Finset.powerset_univ]
    exact Finset.sum_powerset_neg_one_pow_card_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum : ∑ T, Finsupp.single (Quot.mk _ (R T) : YClass M) ((-1 : ℤ) ^ T.card) =
      (-1 : ℤ) ^ n • (Finsupp.single (Quot.mk _ ⟨N', h'⟩ : YClass M) (1 : ℤ) -
        Finsupp.single (Quot.mk _ ⟨N, h⟩ : YClass M) 1) := by
    rw [← sub_zero (∑ T, _), ← Finsupp.single_zero (Quot.mk _ ⟨N, h⟩ : YClass M), ← hzero,
      Finsupp.single_finsetSum, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single Finset.univ (fun T _ hT => by simp [R, hT]) (by simp)]
    simp [R, smul_sub]
  rw [hsum] at key
  rcases neg_one_pow_eq_or ℤ n with e | e <;> rw [e] at key
  · rwa [one_smul] at key
  · rw [neg_one_smul] at key
    exact neg_mem_iff.1 key

end Canon
