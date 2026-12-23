/-
Existence of disjoint unions of families of surfaces.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexPieces
import Canon.StatementNotions.OpenModuli.OpenClosedFamily

/-!
# Existence of unions

The disjoint union of the surfaces under two families is the surface under a family that is the
union of both.

## Main results

* `StatementNotions.OpenModuli.OpenClosedFamily.exists_isUnion`
-/

open ChainFactorization Set Filter Topology Function Manifold TopologicalSpace
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Collars

variable {a b c d n : ℕ}

/-- The boundaries of a union are those of its two parts. -/
theorem exists_union_index (k : Fin (a + b) ⊕ Fin (c + d)) :
    (∃ l : Fin a ⊕ Fin c, l.map (Fin.castAdd b) (Fin.castAdd d) = k) ∨
      ∃ l : Fin b ⊕ Fin d, l.map (Fin.natAdd a) (Fin.natAdd c) = k := by
  rcases k with k | k <;> induction k using Fin.addCases with
  | left k => exact .inl ⟨by first | exact .inl k | exact .inr k, rfl⟩
  | right k => exact .inr ⟨by first | exact .inl k | exact .inr k, rfl⟩

theorem collarRadius_map (f : Fin a → Fin b) (g : Fin c → Fin d) (k : Fin a ⊕ Fin c) :
    collarRadius (k.map f g) = collarRadius k := by
  rcases k with k | k <;> rfl

theorem collar_map (f : Fin a → Fin b) (g : Fin c → Fin d) (k : Fin a ⊕ Fin c) :
    collar (k.map f g) = collar k := by
  rcases k with k | k <;> rfl

/-- The collars of the boundaries of a union. -/
theorem exists_union_collars {W : Type*}
    (f : ∀ k : Fin a ⊕ Fin c, ExtendedSimplex n → collar k → W)
    (g : ∀ k : Fin b ⊕ Fin d, ExtendedSimplex n → collar k → W) :
    ∃ e : ∀ k : Fin (a + b) ⊕ Fin (c + d), ExtendedSimplex n → collar k → W,
      (∀ k t z w, w.1 = z.1 → e (k.map (Fin.castAdd _) (Fin.castAdd _)) t w = f k t z) ∧
        ∀ k t z w, w.1 = z.1 → e (k.map (Fin.natAdd _) (Fin.natAdd _)) t w = g k t z := by
  let p : Fin (a + b) → ExtendedSimplex n → collar (.inl 0 : Fin 1 ⊕ Fin 0) → W :=
    Fin.append (fun k => f (.inl k)) fun k => g (.inl k)
  let q : Fin (c + d) → ExtendedSimplex n → collar (.inr 0 : Fin 0 ⊕ Fin 1) → W :=
    Fin.append (fun k => f (.inr k)) fun k => g (.inr k)
  have p1 : ∀ k, p (Fin.castAdd b k) = f (.inl k) := Fin.append_left _ _
  have p2 : ∀ k, p (Fin.natAdd a k) = g (.inl k) := Fin.append_right _ _
  have q1 : ∀ k, q (Fin.castAdd d k) = f (.inr k) := Fin.append_left _ _
  have q2 : ∀ k, q (Fin.natAdd c k) = g (.inr k) := Fin.append_right _ _
  refine ⟨fun | .inl k => p k | .inr k => q k, ?_, ?_⟩
  · rintro (k | k) t z w h
    · exact (congrFun (congrFun (p1 k) t) w).trans (congrArg (f (.inl k) t) (Subtype.ext h))
    · exact (congrFun (congrFun (q1 k) t) w).trans (congrArg (f (.inr k) t) (Subtype.ext h))
  · rintro (k | k) t z w h
    · exact (congrFun (congrFun (p2 k) t) w).trans (congrArg (g (.inl k) t) (Subtype.ext h))
    · exact (congrFun (congrFun (q2 k) t) w).trans (congrArg (g (.inr k) t) (Subtype.ext h))

/-- A property of the collar of a boundary holds for the boundary as one of a union. -/
theorem union_collar_induction {W : Type*}
    (P : ∀ U : Opens (EuclideanHalfSpace 2), (EuclideanHalfSpace 2 → ℝ) →
      (ExtendedSimplex n → U → W) → Prop) {p : Fin a → Fin b} {q : Fin c → Fin d}
    {k : Fin a ⊕ Fin c} {f : ExtendedSimplex n → collar k → W}
    {e : ExtendedSimplex n → collar (k.map p q) → W} (h : ∀ t z w, w.1 = z.1 → e t w = f t z)
    (hf : P (collar k) (collarRadius k) f) :
    P (collar (k.map p q)) (collarRadius (k.map p q)) e := by
  rcases k with k | k
  · obtain rfl : e = f := funext fun t => funext fun z => h t z z rfl
    exact hf
  · obtain rfl : e = f := funext fun t => funext fun z => h t z z rfl
    exact hf

variable {W : Type*} {f : ∀ k : Fin a ⊕ Fin c, ExtendedSimplex n → collar k → W}
  {g : ∀ k : Fin b ⊕ Fin d, ExtendedSimplex n → collar k → W}
  {e : ∀ k : Fin (a + b) ⊕ Fin (c + d), ExtendedSimplex n → collar k → W}
  (h1 : ∀ k t z w, w.1 = z.1 → e (k.map (Fin.castAdd _) (Fin.castAdd _)) t w = f k t z)
  (h2 : ∀ k t z w, w.1 = z.1 → e (k.map (Fin.natAdd _) (Fin.natAdd _)) t w = g k t z)

include h1 h2

/-- The points in the collars of a union. -/
theorem union_collar_cases (k : Fin (a + b) ⊕ Fin (c + d)) (t : ExtendedSimplex n) (w : collar k) :
    (∃ l, ∃ z : collar l, l.map (Fin.castAdd b) (Fin.castAdd d) = k ∧
      collarRadius l z = collarRadius k w ∧ e k t w = f l t z) ∨
    ∃ l, ∃ z : collar l, l.map (Fin.natAdd a) (Fin.natAdd c) = k ∧
      collarRadius l z = collarRadius k w ∧ e k t w = g l t z := by
  obtain ⟨l, rfl⟩ | ⟨l, rfl⟩ := exists_union_index k
  · exact .inl ⟨l, ⟨w.1, collar_map (Fin.castAdd b) (Fin.castAdd d) l ▸ w.2⟩, rfl,
      (congrFun (collarRadius_map _ _ l) w.1).symm, h1 l t _ w rfl⟩
  · exact .inr ⟨l, ⟨w.1, collar_map (Fin.natAdd a) (Fin.natAdd c) l ▸ w.2⟩, rfl,
      (congrFun (collarRadius_map _ _ l) w.1).symm, h2 l t _ w rfl⟩

theorem union_collar_ne (hf : ∀ k k', k ≠ k' → ∀ t z z', f k t z ≠ f k' t z')
    (hg : ∀ k k', k ≠ k' → ∀ t z z', g k t z ≠ g k' t z') (hfg : ∀ k k' t z z', f k t z ≠ g k' t z')
    (k k' : Fin (a + b) ⊕ Fin (c + d)) (h : k ≠ k') (t : ExtendedSimplex n) (z : collar k)
    (z' : collar k') : e k t z ≠ e k' t z' := by
  obtain ⟨l, w, rfl, -, hw⟩ | ⟨l, w, rfl, -, hw⟩ := union_collar_cases h1 h2 k t z <;>
    obtain ⟨l', w', rfl, -, hw'⟩ | ⟨l', w', rfl, -, hw'⟩ := union_collar_cases h1 h2 k' t z' <;>
    rw [hw, hw']
  · exact hf l l' (fun e => h (e ▸ rfl)) t w w'
  · exact hfg l l' t w w'
  · exact (hfg l' l t w' w).symm
  · exact hg l l' (fun e => h (e ▸ rfl)) t w w'

theorem iUnion_union_collars (t : ExtendedSimplex n) (S : Set ℝ) :
    ⋃ k, e k t '' {z | collarRadius k z ∈ S} =
      (⋃ k, f k t '' {z | collarRadius k z ∈ S}) ∪ ⋃ k, g k t '' {z | collarRadius k z ∈ S} := by
  ext x
  simp only [mem_iUnion, mem_union, mem_image]
  constructor
  · rintro ⟨k, w, hw, rfl⟩
    obtain ⟨l, z, -, hz, h⟩ | ⟨l, z, -, hz, h⟩ := union_collar_cases h1 h2 k t w
    · exact .inl ⟨l, z, (congrArg (· ∈ S) hz).mpr hw, h.symm⟩
    · exact .inr ⟨l, z, (congrArg (· ∈ S) hz).mpr hw, h.symm⟩
  · rintro (⟨l, z, hz, rfl⟩ | ⟨l, z, hz, rfl⟩)
    · exact ⟨l.map (Fin.castAdd b) (Fin.castAdd d), ⟨z.1, (collar_map _ _ l).symm ▸ z.2⟩,
        (congrArg (· ∈ S) (congrFun (collarRadius_map _ _ l) z.1)).mpr hz, h1 l t z _ rfl⟩
    · exact ⟨l.map (Fin.natAdd a) (Fin.natAdd c), ⟨z.1, (collar_map _ _ l).symm ▸ z.2⟩,
        (congrArg (· ∈ S) (congrFun (collarRadius_map _ _ l) z.1)).mpr hz, h2 l t z _ rfl⟩

end Collars

namespace OpenClosedFamily

variable {L : Type u} {α α' β β' : OpenClosedBoundary L} {n : ℕ}

/-- Disjoint unions of families of surfaces exist. -/
theorem exists_isUnion (X : OpenClosedFamily α α' n) (Y : OpenClosedFamily β β' n) :
    ∃ (Z : OpenClosedFamily (α.union β) (α'.union β') n) (i : _) (j : _), IsUnion X Y Z i j := by
  let W := X.carrier ⊕ Y.carrier
  have hi : IsEmbeddingFamily fun _ : ExtendedSimplex n => (Sum.inl : X.carrier → W) :=
    .const n isLocalDiffeomorphAt_inl Sum.inl_injective
  have hj : IsEmbeddingFamily fun _ : ExtendedSimplex n => (Sum.inr : Y.carrier → W) :=
    .const n isLocalDiffeomorphAt_inr Sum.inr_injective
  let J : ExtendedSimplex n → ∀ w : W, TangentSpace (𝓡∂ 2) w →L[ℝ] TangentSpace (𝓡∂ 2) w :=
    fun b w => match w with
      | .inl x => show Plane →L[ℝ] Plane from X.J b x
      | .inr y => show Plane →L[ℝ] Plane from Y.J b y
  have hiJ : ∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (Sum.inl : X.carrier → W) x (X.J b x v) =
      J b (.inl x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Sum.inl : X.carrier → W) x v) := fun b x v => by
    rw [mfderiv_sumInl (p := .inl x)]
    rfl
  have hjJ : ∀ b y v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (Sum.inr : Y.carrier → W) y (Y.J b y v) =
      J b (.inr y) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Sum.inr : Y.carrier → W) y v) := fun b y v => by
    rw [mfderiv_sumInr]
    rfl
  have hJ : IsComplexFamily J := by
    refine ⟨?_, ?_⟩
    · rintro b (x | y) v
      · exact X.isComplexFamily.1 b x v
      · exact Y.isComplexFamily.1 b y v
    · rintro ⟨b, x | y⟩
      · exact contMDiffAt_endomorphism hi X.isComplexFamily hiJ b x
      · exact contMDiffAt_endomorphism hj Y.isComplexFamily hjJ b y
  have hci : ∀ {U : Opens (EuclideanHalfSpace 2)} {c : ExtendedSimplex n → U → X.carrier}
      {E : Set U}, IsCollar X.J c E → IsCollar J (fun b z => (.inl (c b z) : W)) E :=
    fun {U c E} hc => ⟨hi.comp hc.1, fun b z v => by
      have h := mfderiv_comp z (hi.mdifferentiableAt b _) (hc.1.mdifferentiableAt b z)
      refine (DFunLike.congr_fun h _).trans (Eq.trans ?_
        (congrArg (J b (.inl (c b z))) (DFunLike.congr_fun h v)).symm)
      exact (congrArg _ (hc.2.1 b z v)).trans (hiJ b _ _),
      fun b b' z hz => congrArg Sum.inl (hc.2.2 b b' z hz)⟩
  have hcj : ∀ {U : Opens (EuclideanHalfSpace 2)} {c : ExtendedSimplex n → U → Y.carrier}
      {E : Set U}, IsCollar Y.J c E → IsCollar J (fun b z => (.inr (c b z) : W)) E :=
    fun {U c E} hc => ⟨hj.comp hc.1, fun b z v => by
      have h := mfderiv_comp z (hj.mdifferentiableAt b _) (hc.1.mdifferentiableAt b z)
      refine (DFunLike.congr_fun h _).trans (Eq.trans ?_
        (congrArg (J b (.inr (c b z))) (DFunLike.congr_fun h v)).symm)
      exact (congrArg _ (hc.2.1 b z v)).trans (hjJ b _ _),
      fun b b' z hz => congrArg Sum.inr (hc.2.2 b b' z hz)⟩
  obtain ⟨cin, in1, in2⟩ := exists_union_collars (fun k b z => (.inl (X.incoming k b z) : W))
    fun k b z => .inr (Y.incoming k b z)
  obtain ⟨cout, out1, out2⟩ := exists_union_collars (fun k b z => (.inl (X.outgoing k b z) : W))
    fun k b z => .inr (Y.outgoing k b z)
  have b₀ : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  let l : (𝓡∂ 2).boundary W → L := fun w => match w with
    | ⟨.inl x, hx⟩ => X.label ⟨x, (hi.mem_boundary_iff b₀).1 hx⟩
    | ⟨.inr y, hy⟩ => Y.label ⟨y, (hj.mem_boundary_iff b₀).1 hy⟩
  let Z : OpenClosedFamily (α.union β) (α'.union β') n :=
    { carrier := W
      J := J
      isComplexFamily := hJ
      incoming := cin
      isCollar_incoming := fun k => by
        obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := exists_union_index k
        · exact union_collar_induction (fun U r c => IsCollar J c {z | r z < 2}) (in1 k)
            (hci (X.isCollar_incoming k))
        · exact union_collar_induction (fun U r c => IsCollar J c {z | r z < 2}) (in2 k)
            (hcj (Y.isCollar_incoming k))
      tendsto_incoming := fun k b => by
        obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := exists_union_index k
        · exact union_collar_induction (fun U r c => Tendsto (c b) (comap (fun z => r z) (𝓝[>] 1))
            (cocompact W)) (in1 k)
            (IsClosedEmbedding.inl.tendsto_cocompact.comp (X.tendsto_incoming k b))
        · exact union_collar_induction (fun U r c => Tendsto (c b) (comap (fun z => r z) (𝓝[>] 1))
            (cocompact W)) (in2 k)
            (IsClosedEmbedding.inr.tendsto_cocompact.comp (Y.tendsto_incoming k b))
      incoming_ne := union_collar_ne in1 in2
        (fun k k' h b z z' => Sum.inl_injective.ne (X.incoming_ne k k' h b z z'))
        (fun k k' h b z z' => Sum.inr_injective.ne (Y.incoming_ne k k' h b z z'))
        fun _ _ _ _ _ => Sum.inl_ne_inr
      outgoing := cout
      isCollar_outgoing := fun k => by
        obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := exists_union_index k
        · exact union_collar_induction (fun U r c => IsCollar J c {z | 4 < r z}) (out1 k)
            (hci (X.isCollar_outgoing k))
        · exact union_collar_induction (fun U r c => IsCollar J c {z | 4 < r z}) (out2 k)
            (hcj (Y.isCollar_outgoing k))
      tendsto_outgoing := fun k b => by
        obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := exists_union_index k
        · exact union_collar_induction (fun U r c => Tendsto (c b) (comap (fun z => r z) (𝓝[<] 8))
            (cocompact W)) (out1 k)
            (IsClosedEmbedding.inl.tendsto_cocompact.comp (X.tendsto_outgoing k b))
        · exact union_collar_induction (fun U r c => Tendsto (c b) (comap (fun z => r z) (𝓝[<] 8))
            (cocompact W)) (out2 k)
            (IsClosedEmbedding.inr.tendsto_cocompact.comp (Y.tendsto_outgoing k b))
      outgoing_ne := union_collar_ne out1 out2
        (fun k k' h b z z' => Sum.inl_injective.ne (X.outgoing_ne k k' h b z z'))
        (fun k k' h b z z' => Sum.inr_injective.ne (Y.outgoing_ne k k' h b z z'))
        fun _ _ _ _ _ => Sum.inl_ne_inr
      radius_le_radius := fun k k' b z w h => by
        obtain ⟨l, u, -, hu, hz⟩ | ⟨l, u, -, hu, hz⟩ := union_collar_cases in1 in2 k b z <;>
          obtain ⟨l', u', -, hu', hw⟩ | ⟨l', u', -, hu', hw⟩ :=
            union_collar_cases out1 out2 k' b w <;>
          rw [hz, hw] at h <;> refine hu'.ge.trans (le_trans ?_ hu.le)
        · exact X.radius_le_radius l l' b u u' (Sum.inl_injective h)
        · exact (Sum.inl_ne_inr h).elim
        · exact (Sum.inr_ne_inl h).elim
        · exact Y.radius_le_radius l l' b u u' (Sum.inr_injective h)
      isCompact_core := fun b => by
        have hin : ⋃ k, cin k b '' {z | collarRadius k z < 2} =
            Sum.inl '' (⋃ k, X.incoming k b '' {z | collarRadius k z < 2}) ∪
              Sum.inr '' ⋃ k, Y.incoming k b '' {z | collarRadius k z < 2} := by
          rw [image_iUnion, image_iUnion]
          simp only [image_image]
          exact iUnion_union_collars in1 in2 b (Iio 2)
        have hout : ⋃ k, cout k b '' {z | 4 < collarRadius k z} =
            Sum.inl '' (⋃ k, X.outgoing k b '' {z | 4 < collarRadius k z}) ∪
              Sum.inr '' ⋃ k, Y.outgoing k b '' {z | 4 < collarRadius k z} := by
          rw [image_iUnion, image_iUnion]
          simp only [image_image]
          exact iUnion_union_collars out1 out2 b (Ioi 4)
        convert ((X.isCompact_core b).image continuous_inl).union
          ((Y.isCompact_core b).image continuous_inr) using 1
        refine (congrArg compl (congrArg₂ _ hin hout)).trans ?_
        rw [union_union_union_comm, ← image_union, ← image_union, inl_compl_union_inr_compl]
      nonempty_boundary := by
        rintro b (x | y)
        · obtain ⟨x', hx, hx'⟩ | ⟨k, z, h⟩ := X.nonempty_boundary b x
          · exact .inl ⟨.inl x', continuous_inl.image_connectedComponent_subset x
              (mem_image_of_mem _ hx), (hi.mem_boundary_iff b₀).2 hx'⟩
          · exact .inr ⟨Fin.castAdd _ k, z, (congrArg (· ∈ _) (in1 (.inl k) b z z rfl)).mpr
              (continuous_inl.image_connectedComponent_subset x (mem_image_of_mem _ h))⟩
        · obtain ⟨y', hy, hy'⟩ | ⟨k, z, h⟩ := Y.nonempty_boundary b y
          · exact .inl ⟨.inr y', continuous_inr.image_connectedComponent_subset y
              (mem_image_of_mem _ hy), (hj.mem_boundary_iff b₀).2 hy'⟩
          · exact .inr ⟨Fin.natAdd _ k, z, (congrArg (· ∈ _) (in2 (.inl k) b z z rfl)).mpr
              (continuous_inr.image_connectedComponent_subset y (mem_image_of_mem _ h))⟩
      label := l
      isLocallyConstant_label := by
        refine (IsLocallyConstant.iff_exists_open _).2 ?_
        rintro ⟨x | y, hw⟩
        · obtain ⟨U, hU, hx, h⟩ := X.isLocallyConstant_label.exists_open
            ⟨x, (hi.mem_boundary_iff b₀).1 hw⟩
          obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
          refine ⟨_, (isOpenMap_inl V hV).preimage continuous_subtype_val, ⟨x, hx, rfl⟩, ?_⟩
          rintro ⟨_, _⟩ ⟨x', hx', rfl⟩
          exact h ⟨x', _⟩ hx'
        · obtain ⟨U, hU, hy, h⟩ := Y.isLocallyConstant_label.exists_open
            ⟨y, (hj.mem_boundary_iff b₀).1 hw⟩
          obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
          refine ⟨_, (isOpenMap_inr V hV).preimage continuous_subtype_val, ⟨y, hy, rfl⟩, ?_⟩
          rintro ⟨_, _⟩ ⟨y', hy', rfl⟩
          exact h ⟨y', _⟩ hy'
      label_incoming := fun k b z => by
        rintro ⟨w, hw⟩ h
        induction k using Fin.addCases with
        | left k =>
          obtain rfl : w = _ := h.trans (in1 (.inr k) b z z rfl)
          exact (X.label_incoming k b z _ rfl).trans (congrArg₂ (ite _)
            (Fin.append_left α.src β.src k).symm (Fin.append_left α.tgt β.tgt k).symm)
        | right k =>
          obtain rfl : w = _ := h.trans (in2 (.inr k) b z z rfl)
          exact (Y.label_incoming k b z _ rfl).trans (congrArg₂ (ite _)
            (Fin.append_right α.src β.src k).symm (Fin.append_right α.tgt β.tgt k).symm)
      label_outgoing := fun k b z => by
        rintro ⟨w, hw⟩ h
        induction k using Fin.addCases with
        | left k =>
          obtain rfl : w = _ := h.trans (out1 (.inr k) b z z rfl)
          exact (X.label_outgoing k b z _ rfl).trans (congrArg₂ (ite _)
            (Fin.append_left α'.src β'.src k).symm (Fin.append_left α'.tgt β'.tgt k).symm)
        | right k =>
          obtain rfl : w = _ := h.trans (out2 (.inr k) b z z rfl)
          exact (Y.label_outgoing k b z _ rfl).trans (congrArg₂ (ite _)
            (Fin.append_right α'.src β'.src k).symm (Fin.append_right α'.tgt β'.tgt k).symm) }
  refine ⟨Z, fun _ => .inl, fun _ => .inr, ⟨⟨hi, fun b x v => ⟨0, 1, one_pos, ?_⟩, ?_⟩, hiJ⟩,
    ⟨⟨hj, fun b y v => ⟨0, 1, one_pos, ?_⟩, ?_⟩, hjJ⟩, ?_, fun _ _ _ => Sum.inl_ne_inr, in1, in2,
    out1, out2⟩
  · rw [zero_smul, one_smul, zero_add]
    exact hiJ b x v
  · rintro b x ⟨_, hw⟩ rfl
    rfl
  · rw [zero_smul, one_smul, zero_add]
    exact hjJ b y v
  · rintro b y ⟨_, hw⟩ rfl
    rfl
  · rintro b (x | y)
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨y, rfl⟩

end OpenClosedFamily

end StatementNotions.OpenModuli

end
