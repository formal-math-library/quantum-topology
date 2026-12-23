import Canon.Lemmas.PointedMorita.CutVertices
import Canon.Lemmas.PointedMorita.Proofs.CutExtensions

/-!
# Subdivisions by sets of cuts are cofinal

Every factorisation of a morphism `ξ` from the corolla into an active and a cellular morphism
receives maps from the subdivisions of `ξ` by sets of cuts.  Such a map is given by its values at
the vertices, and it extends to one more cut: a new vertex goes to the last vertex with its label.

## Main results

* `FactorizationHomology.isCofinal_cutFactorisation`
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace FactorizationHomology

section Labels

variable {N r : ℕ} {i j v v' : Fin (N + 1)} {κ : Finset ℕ} {c : Fin (r + 1) →o Fin (N + 1)}
  {t : Fin (r + 1)}

/-- The last vertex with a label that is at most `v`. -/
def lastVertex (c : Fin (r + 1) →o Fin (N + 1)) (v : Fin (N + 1)) : Fin (r + 1) :=
  (Finset.univ.filter fun t => c t ≤ v).sup id

theorem le_lastVertex (h : c t ≤ v) : t ≤ lastVertex c v :=
  Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem map_lastVertex_le (h : c 0 ≤ v) : c (lastVertex c v) ≤ v :=
  Finset.sup_induction (p := fun t => c t ≤ v) h
    (fun t ht t' ht' => (max_choice t t').elim (fun h => h.symm ▸ ht) fun h => h.symm ▸ ht')
      fun _ h => (Finset.mem_filter.1 h).2

/-- If no label is left out, every label between the first and the last one belongs to a vertex. -/
theorem map_lastVertex (hc : ∀ e : Fin r, (c e.succ : ℕ) ≤ c e.castSucc + 1) (h₀ : c 0 ≤ v)
    (h₁ : v ≤ c (Fin.last r)) : c (lastVertex c v) = v := by
  refine (map_lastVertex_le h₀).antisymm (le_of_not_gt fun h => ?_)
  obtain ⟨e, he⟩ | he := Fin.eq_castSucc_or_eq_last (lastVertex c v)
  · rw [he] at h
    have := le_lastVertex (Fin.le_def.2 ((hc e).trans (Nat.succ_le_of_lt h)))
    exact absurd (he ▸ this) (not_le.2 Fin.castSucc_lt_succ)
  · exact (h.trans_le h₁).ne (congrArg c he)

variable (i j c κ) in
/-- The function `φ` sends the vertices between the labels `i` and `j`, with the set of cuts `κ`, to
vertices with the same labels, in increasing order, and the ends to the ends. -/
structure IsFactor (φ : Fin (N + 1) ×ₗ ℕ → Fin (r + 1)) : Prop where
  mono : MonotoneOn φ (cutVertices i j κ).1
  label : ∀ ω ∈ (cutVertices i j κ).1, c (φ ω) = (ofLex ω).1
  zero : φ (toLex (i, 0)) = 0
  last : φ (toLex (j, 1)) = Fin.last r

open Classical in
/-- Without cuts there is such a function. -/
theorem isFactor_empty (hi : c 0 = i) (hj : c (Fin.last r) = j) :
    IsFactor i j ∅ c fun ω => if ω = toLex (i, 0) then 0 else Fin.last r := by
  have hij : i ≤ j := hi ▸ hj ▸ c.monotone (Fin.zero_le _)
  have h : ∀ ω ∈ (cutVertices i j ∅).1, ω = toLex (i, 0) ∨ ω = toLex (j, 1) := fun ω h =>
    (mem_cutVertices.1 h).imp_right fun h => h.elim id fun h => absurd h.2 (Finset.notMem_empty _)
  have hne : toLex (j, 1) ≠ toLex (i, 0) := fun h => one_ne_zero (congrArg (fun ω => (ofLex ω).2) h)
  refine ⟨fun ω hω ω' hω' hle => ?_, fun ω hω => ?_, if_pos rfl, if_neg hne⟩
  · rcases h ω' hω' with rfl | rfl
    · rw [hle.antisymm (le_of_mem_cutVertices hij hω).1]
    · rw [if_neg hne]
      exact Fin.le_last _
  · rcases h ω hω with rfl | rfl
    · rwa [if_pos rfl]
    · rwa [if_neg hne]

open Classical in
/-- Such a function extends to one more cut. -/
theorem IsFactor.extend {φ : Fin (N + 1) ×ₗ ℕ → Fin (r + 1)} (h : IsFactor i j κ c φ)
    (hi : c 0 = i) (hj : c (Fin.last r) = j)
    (hc : ∀ e : Fin r, (c e.succ : ℕ) ≤ c e.castSucc + 1) {k : ℕ} (hk : ∀ m ∈ κ, m < k) :
    IsFactor i j (insert k κ) c fun ω =>
      if ω ∈ (cutVertices i j κ).1 then φ ω else lastVertex c (ofLex ω).1 := by
  have key : ∀ ω ∈ (cutVertices i j (insert k κ)).1, ω ∉ (cutVertices i j κ).1 →
      (i < (ofLex ω).1 ∧ (ofLex ω).1 < j) ∧ (ofLex ω).2 = k := fun ω hω hω' => by
    rw [mem_cutVertices, not_or, not_or] at hω'
    have := ((mem_cutVertices.1 hω).resolve_left hω'.1).resolve_left hω'.2.1
    exact ⟨this.1, (Finset.mem_insert.1 this.2).resolve_right fun h => hω'.2.2 ⟨this.1, h⟩⟩
  have hm (ω) (hω : ω ∈ (cutVertices i j (insert k κ)).1) (hω' : ω ∉ (cutVertices i j κ).1) :
      c (lastVertex c (ofLex ω).1) = (ofLex ω).1 :=
    map_lastVertex hc (hi.trans_le (key ω hω hω').1.1.le) ((key ω hω hω').1.2.le.trans_eq hj.symm)
  refine ⟨fun ω hω ω' hω' hle => ?_, fun ω hω => ?_,
    (if_pos (mem_cutVertices.2 (.inl rfl))).trans h.zero,
      (if_pos (mem_cutVertices.2 (.inr (.inl rfl)))).trans h.last⟩
  · have hle' : (ofLex ω).1 ≤ (ofLex ω').1 := Prod.Lex.monotone_fst _ _ hle
    split_ifs with h₁ h₂ h₂
    · exact h.mono h₁ h₂ hle
    · exact le_lastVertex ((h.label ω h₁).trans_le hle')
    · refine (c.monotone.reflect_lt ?_).le
      rw [hm ω hω h₁, h.label ω' h₂]
      obtain ⟨⟨h₃, h₄⟩, h₅⟩ := key ω hω h₁
      refine (Prod.Lex.le_iff.1 hle).resolve_right fun ⟨h₆, h₇⟩ => ?_
      rcases mem_cutVertices.1 h₂ with rfl | rfl | h'
      · exact h₃.ne h₆.symm
      · exact h₄.ne h₆
      · exact absurd (hk _ h'.2) (not_lt.2 (h₅.symm.trans_le h₇))
    · exact le_lastVertex ((hm ω hω h₁).trans_le hle')
  · split_ifs with h₁
    exacts [h.label ω h₁, hm ω hω h₁]

end Labels

variable {n : ℕ} {K : Fin n → SimplexCategory} {ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of K}
  {y : DeltaN.ActCell ξ} {κ : CutSet.{u}}

variable (y) in
/-- The labels of a factorisation in a direction. -/
abbrev labels (d : Fin n) : Fin ((y.mid.shape d).len + 1) →o Fin ((K d).len + 1) :=
  (y.cell d).toOrderHom

variable (y) in
/-- The functions of the vertices in a direction that belong to morphisms to a factorisation. -/
abbrev IsFactorIn (κ : Finset ℕ) (d : Fin n)
    (φ : Fin ((K d).len + 1) ×ₗ ℕ → Fin ((y.mid.shape d).len + 1)) : Prop :=
  IsFactor (lowerEnd ξ d) (upperEnd ξ d) κ (labels y d) φ

theorem labels_zero (d : Fin n) : labels y d 0 = lowerEnd ξ d :=
  (congrArg (labels y d) (y.2.1 d).1).symm.trans
    (congrArg (fun f : DeltaN.corolla.{u} n ⟶ DeltaN.of K => (f d).toOrderHom 0) y.fac)

theorem labels_last (d : Fin n) : labels y d (Fin.last _) = upperEnd ξ d :=
  (congrArg (labels y d) (y.2.1 d).2).symm.trans
    (congrArg (fun f : DeltaN.corolla.{u} n ⟶ DeltaN.of K => (f d).toOrderHom 1) y.fac)

/-- The morphism from a subdivision that functions on the vertices give. -/
def ofFactor (φ : ∀ d, Fin ((K d).len + 1) ×ₗ ℕ → Fin ((y.mid.shape d).len + 1))
    (hφ : ∀ d, IsFactorIn y κ.cuts d (φ d)) : (cutFactorisation ξ).obj κ ⟶ y :=
  ⟨fun d => SimplexCategory.Hom.mk ⟨fun e => φ d ((verticesIn ξ κ d).enum e), fun _ _ h =>
      (hφ d).mono (Subtype.prop _) (Subtype.prop _) ((verticesIn ξ κ d).monotone_enum h)⟩,
    funext fun d => SimplexCategory.Hom.ext_one_left _ _
      (((congrArg (φ d) (enum_zero (lowerEnd_le ξ d))).trans (hφ d).zero).trans (y.2.1 d).1.symm)
      (((congrArg (φ d) (enum_last (lowerEnd_le ξ d))).trans (hφ d).last).trans (y.2.1 d).2.symm),
    funext fun d => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      (hφ d).label _ (Subtype.prop _)))⟩

open Classical in
/-- The function on the vertices that a morphism from a subdivision gives. -/
noncomputable def factor (g : (cutFactorisation ξ).obj κ ⟶ y) (d : Fin n)
    (ω : Fin ((K d).len + 1) ×ₗ ℕ) : Fin ((y.mid.shape d).len + 1) :=
  if h : ω ∈ (verticesIn ξ κ d).1 then (g.1 d).toOrderHom ((verticesIn ξ κ d).enum.symm ⟨ω, h⟩)
  else 0

theorem factor_enum (g : (cutFactorisation ξ).obj κ ⟶ y) (d : Fin n)
    (e : Fin ((verticesIn ξ κ d).size + 1)) :
    factor g d ((verticesIn ξ κ d).enum e) = (g.1 d).toOrderHom e :=
  (dif_pos (Subtype.prop _)).trans
    (congrArg (g.1 d).toOrderHom ((verticesIn ξ κ d).enum.symm_apply_apply e))

theorem isFactorIn_factor (g : (cutFactorisation ξ).obj κ ⟶ y) (d : Fin n) :
    IsFactorIn y κ.cuts d (factor g d) := by
  refine ⟨fun ω hω ω' hω' hle => ?_, fun ω hω => ?_, ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := (verticesIn ξ κ d).exists_enum_eq hω
    obtain ⟨e', rfl⟩ := (verticesIn ξ κ d).exists_enum_eq hω'
    rw [factor_enum, factor_enum]
    exact (g.1 d).toOrderHom.monotone ((verticesIn ξ κ d).enum.le_iff_le.1 hle)
  · obtain ⟨e, rfl⟩ := (verticesIn ξ κ d).exists_enum_eq hω
    rw [factor_enum]
    exact congrArg (fun f : (cutShape ξ).obj κ ⟶ DeltaN.of K => (f d).toOrderHom e) g.2.2
  · rw [← enum_zero (lowerEnd_le ξ d) (κ := κ.cuts), factor_enum]
    exact (congrArg (fun f : DeltaN.corolla.{u} n ⟶ y.mid => (f d).toOrderHom 0) g.2.1).trans
      (y.2.1 d).1
  · rw [← enum_last (lowerEnd_le ξ d) (κ := κ.cuts), factor_enum]
    exact (congrArg (fun f : DeltaN.corolla.{u} n ⟶ y.mid => (f d).toOrderHom 1) g.2.1).trans
      (y.2.1 d).2

theorem factor_ofFactor {φ : ∀ d, Fin ((K d).len + 1) ×ₗ ℕ → Fin ((y.mid.shape d).len + 1)}
    (hφ : ∀ d, IsFactorIn y κ.cuts d (φ d)) {d ω} (hω : ω ∈ (verticesIn ξ κ d).1) :
    factor (ofFactor φ hφ) d ω = φ d ω := by
  obtain ⟨e, rfl⟩ := (verticesIn ξ κ d).exists_enum_eq hω
  exact factor_enum _ d e

/-- A morphism from a subdivision is determined by its functions on the vertices. -/
theorem hom_ext_factor {f g : (cutFactorisation ξ).obj κ ⟶ y}
    (h : ∀ d, ∀ ω ∈ (verticesIn ξ κ d).1, factor f d ω = factor g d ω) : f = g :=
  Subtype.ext (funext fun d => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun e =>
    (factor_enum f d e).symm.trans ((h d _ (Subtype.prop _)).trans (factor_enum g d e)))))

theorem factor_map_comp {κ' : CutSet.{u}} (f : κ ⟶ κ') (g : (cutFactorisation ξ).obj κ' ⟶ y) {d ω}
    (hω : ω ∈ (verticesIn ξ κ d).1) :
    factor ((cutFactorisation ξ).map f ≫ g) d ω = factor g d ω := by
  obtain ⟨e, rfl⟩ := (verticesIn ξ κ d).exists_enum_eq hω
  rw [factor_enum, ← FiniteChain.enum_place (cutVertices_mono f.down), factor_enum]
  rfl

/-- **The subdivisions of `ξ` by sets of cuts are cofinal** among its factorisations into an active
and a cellular morphism. -/
theorem isCofinal_cutFactorisation : InfinityCat.IsCofinal (nerveMap (cutFactorisation ξ).op) := by
  classical
  refine CutSet.isCofinal_of_extension (fun {κ N y f g} h₁ h₂ => hom_ext_factor fun d ω hω => ?_)
    fun y => ?_
  · have key : ω ∈ (verticesIn ξ κ d).1 ∨ ω ∈ (verticesIn ξ (CutSet.add ∅ N) d).1 := by
      rcases mem_cutVertices.1 hω with h | h | ⟨h, h'⟩
      · exact .inl (mem_cutVertices.2 (.inl h))
      · exact .inl (mem_cutVertices.2 (.inr (.inl h)))
      · rcases Finset.mem_insert.1 h' with h' | h'
        · exact .inr (mem_cutVertices.2 (.inr (.inr ⟨h, Finset.mem_insert.2 (.inl h')⟩)))
        · exact .inl (mem_cutVertices.2 (.inr (.inr ⟨h, h'⟩)))
    rcases key with h | h
    · rw [← factor_map_comp (κ.left N) f h, h₁, factor_map_comp (κ.left N) g h]
    · rw [← factor_map_comp (CutSet.right κ.cuts N) f h, h₂,
        factor_map_comp (CutSet.right κ.cuts N) g h]
  · have hc : ∀ d, ∀ e : Fin (y.mid.shape d).len,
        (labels y d e.succ : ℕ) ≤ labels y d e.castSucc + 1 := y.2.2.1
    have h₀ (N : ℕ) (d : Fin n) := (isFactor_empty (labels_zero (y := y) d) (labels_last d)).extend
      (labels_zero d) (labels_last d) (hc d) (k := N) fun _ h => absurd h (Finset.notMem_empty _)
    refine ⟨fun N => ofFactor (κ := CutSet.add ∅ N) _ (h₀ N), fun κ N hN g => ?_⟩
    have h₁ (d : Fin n) := (isFactorIn_factor g d).extend (labels_zero d) (labels_last d) (hc d) hN
    refine ⟨ofFactor (κ := CutSet.add κ.cuts N) _ h₁, hom_ext_factor fun d ω hω => ?_,
      hom_ext_factor fun d ω hω => ?_⟩
    · exact (factor_map_comp (κ.left N) _ hω).trans ((factor_ofFactor h₁
        (cutVertices_mono (κ.left N).down hω)).trans (if_pos hω))
    · refine (factor_map_comp (CutSet.right κ.cuts N) _ hω).trans ((factor_ofFactor h₁
        (cutVertices_mono (CutSet.right κ.cuts N).down hω)).trans
          (Eq.trans ?_ (factor_ofFactor (h₀ N) hω).symm))
      rcases mem_cutVertices.1 hω with rfl | rfl | ⟨h, h'⟩
      · rw [if_pos (mem_cutVertices.2 (.inl rfl)), (h₀ N d).zero]
        exact (isFactorIn_factor g d).zero
      · rw [if_pos (mem_cutVertices.2 (.inr (.inl rfl))), (h₀ N d).last]
        exact (isFactorIn_factor g d).last
      · obtain rfl : _ = N := (Finset.mem_insert.1 h').resolve_right (Finset.notMem_empty _)
        have hne {m : Finset ℕ} (hm : (ofLex ω).2 ∉ m) :
            ω ∉ (cutVertices (lowerEnd ξ d) (upperEnd ξ d) m).1 := fun h'' => by
          rcases mem_cutVertices.1 h'' with rfl | rfl | h''
          exacts [h.1.false, h.2.false, hm h''.2]
        rw [if_neg (hne fun h => (hN _ h).false), if_neg (hne (Finset.notMem_empty _))]

end FactorizationHomology
