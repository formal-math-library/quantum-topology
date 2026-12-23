import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.VertexSets

/-!
# Filling the simplex of a special horn

Given data on the simplex with vertices `x, y, x, y` and on a union of faces of the simplex with
vertices `x, y` and the rest, the simplex with vertices `x, y, x, y` and the rest is filled by
inner horns: its faces avoiding the second vertex and those containing only the second and the
fourth of the first four are degenerate, and three horns fill the faces on all four and a set of
further vertices.
-/

open CategoryTheory Simplicial Opposite

namespace SSet

universe u

open stdSimplex

variable {S S' : SSet.{u}} {F : S ⟶ S'}

namespace SpecialHorn

variable {k : ℕ}

/-- The first four vertices. -/
def front (k : ℕ) : Finset (Fin (k + 5)) :=
  Finset.univ.filter (·.val < 4)

/-- The other vertices. -/
def tail (k : ℕ) : Finset (Fin (k + 5)) :=
  Finset.univ.filter (4 ≤ ·.val)

theorem mem_front {i : Fin (k + 5)} : i ∈ front k ↔ i.val < 4 := by simp [front]

theorem mem_tail {i : Fin (k + 5)} : i ∈ tail k ↔ 4 ≤ i.val := by simp [tail]

/-- The vertices `0, 2` go to `0`, the vertices `1, 3` to `1`, and the others move down by two. -/
def collapse (i : Fin (k + 5)) : Fin (k + 3) :=
  if i.val < 4 then ⟨i.val % 2, by omega⟩ else ⟨i.val - 2, by omega⟩

theorem val_collapse (i : Fin (k + 5)) :
    (collapse i).val = if i.val < 4 then i.val % 2 else i.val - 2 := by
  unfold collapse
  split_ifs <;> rfl

/-- A set of vertices is collapsible if it does not contain the vertex `1` with `0` or `2`. -/
def Collapsible (V : Finset (Fin (k + 5))) : Prop :=
  ∀ i ∈ V, ∀ j ∈ V, i.val = 1 → j.val ≠ 0 ∧ j.val ≠ 2

theorem Collapsible.mono {V W : Finset (Fin (k + 5))} (h : Collapsible W) (hVW : V ⊆ W) :
    Collapsible V :=
  fun i hi j hj ↦ h i (hVW hi) j (hVW hj)

/-- A simplex on a collapsible set of vertices, collapsed. -/
def collapseSimplex {m : SimplexCategoryᵒᵖ} (x : (Δ[k + 4] : SSet.{u}).obj m)
    (hx : Collapsible (vertices x)) : (Δ[k + 2] : SSet.{u}).obj m :=
  objMk ⟨collapse ∘ asOrderHom x, fun i j hij ↦ Fin.le_def.2 (by
    have h : (asOrderHom x i).val ≤ (asOrderHom x j).val := (asOrderHom x).monotone hij
    have := hx _ (mem_vertices.2 ⟨i, rfl⟩) _ (mem_vertices.2 ⟨j, rfl⟩)
    simp only [Function.comp_apply, val_collapse]
    split_ifs <;> omega)⟩

theorem vertices_collapseSimplex {m : SimplexCategoryᵒᵖ} (x : (Δ[k + 4] : SSet.{u}).obj m)
    (hx : Collapsible (vertices x)) :
    vertices (collapseSimplex x hx) = (vertices x).image collapse := by
  rw [vertices, vertices, Finset.image_image]
  rfl

/-- A simplex on the first four vertices, in the simplex of dimension three. -/
def frontSimplex {m : SimplexCategoryᵒᵖ} (x : (Δ[k + 4] : SSet.{u}).obj m)
    (hx : vertices x ⊆ front k) : (Δ[3] : SSet.{u}).obj m :=
  objMk ⟨fun i ↦ ⟨(asOrderHom x i).val, mem_front.1 (hx (mem_vertices.2 ⟨i, rfl⟩))⟩,
    fun _ _ h ↦ (asOrderHom x).monotone h⟩

theorem frontSimplex_map {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m')
    (x : (Δ[k + 4] : SSet.{u}).obj m) (hx : vertices x ⊆ front k)
    (hx' : vertices ((Δ[k + 4] : SSet.{u}).map a x) ⊆ front k) :
    frontSimplex ((Δ[k + 4] : SSet.{u}).map a x) hx' =
      (Δ[3] : SSet.{u}).map a (frontSimplex x hx) :=
  rfl

theorem collapseSimplex_map {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m')
    (x : (Δ[k + 4] : SSet.{u}).obj m) (hx : Collapsible (vertices x))
    (hx' : Collapsible (vertices ((Δ[k + 4] : SSet.{u}).map a x))) :
    collapseSimplex ((Δ[k + 4] : SSet.{u}).map a x) hx' =
      (Δ[k + 2] : SSet.{u}).map a (collapseSimplex x hx) :=
  rfl

variable (𝓤 : LowerSet (Finset (Fin (k + 3))))

/-- The faces given at the start. -/
def base : LowerSet (Finset (Fin (k + 5))) where
  carrier := {V | V ⊆ front k ∨ Collapsible V ∧ V.image collapse ∈ 𝓤}
  lower' _ _ h := Or.imp h.trans fun hW ↦
    ⟨hW.1.mono h, 𝓤.lower (Finset.image_subset_image h) hW.2⟩

/-- The faces on the first four vertices and a member of a collection of sets of others. -/
def over (D : Finset (Finset (Fin (k + 5)))) : LowerSet (Finset (Fin (k + 5))) where
  carrier := {V | ∃ Q ∈ D, V ⊆ front k ∪ Q}
  lower' := fun _ _ h ⟨Q, hQ, hV⟩ ↦ ⟨Q, hQ, h.trans hV⟩

variable {𝓤} (β : (Δ[3] : SSet.{u}) ⟶ S) (σ : (ofVertices.{u} 𝓤 : SSet.{u}) ⟶ S)

/-- The data at the front agree with the collapsed ones. -/
def Agree : Prop :=
  ∀ (m : SimplexCategoryᵒᵖ) (x : (Δ[k + 4] : SSet.{u}).obj m) (h₁ : vertices x ⊆ front k)
    (h₂ : Collapsible (vertices x)) (h₃ : vertices (collapseSimplex x h₂) ∈ 𝓤),
      β.app m (frontSimplex x h₁) = σ.app m ⟨collapseSimplex x h₂, h₃⟩

/-- A map extends the data if it takes the front by the one and collapsed simplices by the
other. -/
def Extends {𝓕 : LowerSet (Finset (Fin (k + 5)))}
    (φ : (ofVertices.{u} 𝓕 : SSet.{u}) ⟶ S) : Prop :=
  (∀ (m : SimplexCategoryᵒᵖ) (x : (Δ[k + 4] : SSet.{u}).obj m) (hx : vertices x ∈ 𝓕)
      (h₁ : vertices x ⊆ front k), φ.app m ⟨x, hx⟩ = β.app m (frontSimplex x h₁)) ∧
    ∀ (m : SimplexCategoryᵒᵖ) (x : (Δ[k + 4] : SSet.{u}).obj m) (hx : vertices x ∈ 𝓕)
      (h₂ : Collapsible (vertices x)) (h₃ : vertices (collapseSimplex x h₂) ∈ 𝓤),
      φ.app m ⟨x, hx⟩ = σ.app m ⟨collapseSimplex x h₂, h₃⟩

variable {β σ}

theorem Extends.of_comp {𝓕 𝓕' : LowerSet (Finset (Fin (k + 5)))} (h : 𝓕 ≤ 𝓕')
    (hb : base 𝓤 ≤ 𝓕) {φ : (ofVertices.{u} 𝓕 : SSet.{u}) ⟶ S} (hφ : Extends β σ φ)
    {ψ : (ofVertices.{u} 𝓕' : SSet.{u}) ⟶ S}
    (e : Subcomplex.homOfLE (ofVertices_mono h) ≫ ψ = φ) : Extends β σ ψ := by
  refine ⟨fun m x _ h₁ ↦ ?_, fun m x _ h₂ h₃ ↦ ?_⟩
  · rw [← hφ.1 m x (hb (Or.inl h₁)) h₁, ← e]
    rfl
  · rw [← hφ.2 m x (hb (Or.inr ⟨h₂, vertices_collapseSimplex x h₂ ▸ h₃⟩)) h₂ h₃, ← e]
    rfl

theorem exists_extends_base (hβσ : Agree β σ) :
    ∃ φ : (ofVertices.{u} (base 𝓤) : SSet.{u}) ⟶ S, Extends β σ φ := by
  have hval : ∀ m (x : (ofVertices.{u} (base 𝓤)).obj m), ∃ s : S.obj m,
      (∀ h₁ : vertices x.1 ⊆ front k, s = β.app m (frontSimplex x.1 h₁)) ∧
      ∀ (h₂ : Collapsible (vertices x.1)) (h₃ : vertices (collapseSimplex x.1 h₂) ∈ 𝓤),
        s = σ.app m ⟨collapseSimplex x.1 h₂, h₃⟩ := fun m x ↦ by
    rcases x.2 with h₁ | ⟨h₂, h₃⟩
    · exact ⟨_, fun _ ↦ rfl, fun h₂ h₃ ↦ hβσ m x.1 h₁ h₂ h₃⟩
    · rw [← vertices_collapseSimplex x.1 h₂] at h₃
      exact ⟨_, fun h₁ ↦ (hβσ m x.1 h₁ h₂ h₃).symm, fun _ _ ↦ rfl⟩
  choose val hfront hcollapse using hval
  have hnat : ∀ {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m')
      (x : (ofVertices.{u} (base 𝓤)).obj m),
      val m' ⟨(Δ[k + 4] : SSet.{u}).map a x.1, (ofVertices (base 𝓤)).map a x.2⟩ =
        S.map a (val m x) := fun {m m'} a x ↦ by
    have hle := vertices_map_subset a x.1
    by_cases h₁ : vertices x.1 ⊆ front k
    · rw [hfront m x h₁, hfront m' ⟨_, (ofVertices (base 𝓤)).map a x.2⟩ (hle.trans h₁)]
      refine Eq.trans (congrArg (β.app m') (frontSimplex_map a x.1 h₁ (hle.trans h₁))) ?_
      exact NatTrans.naturality_apply β a (frontSimplex x.1 h₁)
    · have h₂ := (x.2.resolve_left h₁).1
      have h₃ : vertices (collapseSimplex x.1 h₂) ∈ 𝓤 := by
        rw [vertices_collapseSimplex]
        exact (x.2.resolve_left h₁).2
      have h₄ : vertices (collapseSimplex ((Δ[k + 4] : SSet.{u}).map a x.1) (h₂.mono hle)) ∈ 𝓤 := by
        rw [collapseSimplex_map a x.1 h₂]
        exact 𝓤.lower (vertices_map_subset a _) h₃
      rw [hcollapse m x h₂ h₃,
        hcollapse m' ⟨_, (ofVertices (base 𝓤)).map a x.2⟩ (h₂.mono hle) h₄]
      refine Eq.trans (congrArg (σ.app m')
        (show (⟨_, h₄⟩ : (ofVertices.{u} 𝓤).obj m') =
            (ofVertices.{u} 𝓤).toSSet.map a ⟨collapseSimplex x.1 h₂, h₃⟩ from
          Subtype.ext (collapseSimplex_map a x.1 h₂ (h₂.mono hle)))) ?_
      exact NatTrans.naturality_apply σ a ⟨collapseSimplex x.1 h₂, h₃⟩
  exact ⟨{ app := fun m ↦ ↾(val m)
           naturality := fun m m' a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hnat a x },
    fun m x hx h₁ ↦ hfront m ⟨x, hx⟩ h₁, fun m x hx ↦ hcollapse m ⟨x, hx⟩⟩

theorem mem_base_of_subset {Q : Finset (Fin (k + 5))}
    (hQU : (front k ∪ Q).image collapse ∈ 𝓤) {V : Finset (Fin (k + 5))} (hV : V ⊆ front k ∪ Q)
    (h : ∀ i ∈ V, ∀ j ∈ V, i.val = 1 → j.val ≠ 0 ∧ j.val ≠ 2) : V ∈ base 𝓤 :=
  Or.inr ⟨h, 𝓤.lower (Finset.image_subset_image hV) hQU⟩

theorem notMem_base {V : Finset (Fin (k + 5))} (h₄ : ∃ i ∈ V, 4 ≤ i.val)
    (h₁ : ∃ i ∈ V, i.val = 1) (h₀ : ∃ j ∈ V, j.val = 0 ∨ j.val = 2) : V ∉ base 𝓤 := by
  rintro (h | ⟨h, -⟩)
  · obtain ⟨i, hi, hi'⟩ := h₄
    have := mem_front.1 (h hi)
    omega
  · obtain ⟨i, hi, hi'⟩ := h₁
    obtain ⟨j, hj, hj'⟩ := h₀
    have := h i hi j hj hi'
    omega

theorem notMem_over {D : Finset (Finset (Fin (k + 5)))} {Q V : Finset (Fin (k + 5))}
    (hQ : Q ⊆ tail k) (hQV : Q ⊆ V) (h : ∀ R ∈ D, Q ⊆ R → False) : V ∉ over D := by
  rintro ⟨R, hR, hV⟩
  refine h R hR fun i hi ↦ ?_
  rcases Finset.mem_union.1 (hV (hQV hi)) with hi' | hi'
  · have := mem_front.1 hi'
    have := mem_tail.1 (hQ hi)
    omega
  · exact hi'

/-- The data extend over the faces on the front and any lower collection of sets of other
vertices whose collapses are given. -/
theorem exists_extends [InnerFibration F] (hβσ : Agree β σ) (v : (Δ[k + 4] : SSet.{u}) ⟶ S')
    (hv₁ : ∀ (m : SimplexCategoryᵒᵖ) (x : (Δ[k + 4] : SSet.{u}).obj m)
      (h₁ : vertices x ⊆ front k), F.app m (β.app m (frontSimplex x h₁)) = v.app m x)
    (hv₂ : ∀ (m : SimplexCategoryᵒᵖ) (x : (Δ[k + 4] : SSet.{u}).obj m)
      (h₂ : Collapsible (vertices x)) (h₃ : vertices (collapseSimplex x h₂) ∈ 𝓤),
        F.app m (σ.app m ⟨collapseSimplex x h₂, h₃⟩) = v.app m x)
    (D : Finset (Finset (Fin (k + 5)))) (hlow : IsLowerSet (D : Set (Finset (Fin (k + 5)))))
    (hD : ∀ Q ∈ D, Q ⊆ tail k ∧ (front k ∪ Q).image collapse ∈ 𝓤) :
    ∃ φ : (ofVertices.{u} (base 𝓤 ⊔ over D) : SSet.{u}) ⟶ S,
      Extends β σ φ ∧ φ ≫ F = (ofVertices (base 𝓤 ⊔ over D)).ι ≫ v := by
  classical
  induction D using Finset.induction_on_max_value (fun Q : Finset (Fin (k + 5)) ↦ Q.card) with
  | empty =>
    obtain ⟨φ, hφ⟩ := exists_extends_base hβσ
    have hle : base 𝓤 ⊔ over ∅ ≤ base 𝓤 := sup_le le_rfl fun V ⟨Q, hQ, _⟩ ↦ by simp at hQ
    refine ⟨Subcomplex.homOfLE (ofVertices_mono hle) ≫ φ,
      ⟨fun m x hx ↦ hφ.1 m x (hle hx), fun m x hx ↦ hφ.2 m x (hle hx)⟩, ?_⟩
    ext m ⟨x, hx⟩
    change F.app m (φ.app m ⟨x, hle hx⟩) = v.app m x
    rcases hle hx with h₁ | ⟨h₂, h₃⟩
    · exact (congrArg (F.app m) (hφ.1 m x _ h₁)).trans (hv₁ m x h₁)
    · have h₄ : vertices (collapseSimplex x h₂) ∈ 𝓤 := by rwa [vertices_collapseSimplex]
      exact (congrArg (F.app m) (hφ.2 m x _ h₂ h₄)).trans (hv₂ m x h₂ h₄)
  | insert Q s hQs hmax ih =>
    have hs : IsLowerSet (s : Set (Finset (Fin (k + 5)))) := fun R R' hR'R hR ↦ by
      rcases Finset.mem_insert.1 (hlow hR'R (Finset.mem_insert_of_mem hR)) with rfl | h
      · exact absurd (Finset.eq_of_subset_of_card_le hR'R (hmax R hR) ▸ hR) hQs
      · exact h
    obtain ⟨φ, hφ, hφF⟩ := ih hs fun R hR ↦ hD R (Finset.mem_insert_of_mem hR)
    obtain ⟨hQ, hQU⟩ := hD Q (Finset.mem_insert_self Q s)
    obtain rfl | ⟨q, hq⟩ := Q.eq_empty_or_nonempty
    · have hle : base 𝓤 ⊔ over (insert ∅ s) ≤ base 𝓤 ⊔ over s := sup_le le_sup_left fun V hV ↦ by
        obtain ⟨R, hR, hV⟩ := hV
        rcases Finset.mem_insert.1 hR with rfl | hR
        · exact Or.inl (Or.inl (by simpa using hV))
        · exact Or.inr ⟨R, hR, hV⟩
      exact ⟨Subcomplex.homOfLE (ofVertices_mono hle) ≫ φ,
        ⟨fun m x hx ↦ hφ.1 m x (hle hx), fun m x hx ↦ hφ.2 m x (hle hx)⟩,
        by rw [Category.assoc, hφF]; rfl⟩
    have hq4 := mem_tail.1 (hQ hq)
    let T₁ := Q ∪ (front k).filter (·.val ≠ 0)
    let T₂ := Q ∪ (front k).filter (·.val ≠ 3)
    let T₃ := Q ∪ front k
    have hmem : ∀ {i : Fin (k + 5)}, (i ∈ T₁ ↔ i ∈ Q ∨ i.val < 4 ∧ i.val ≠ 0) ∧
        (i ∈ T₂ ↔ i ∈ Q ∨ i.val < 4 ∧ i.val ≠ 3) ∧ (i ∈ T₃ ↔ i ∈ Q ∨ i.val < 4) := by
      simp [T₁, T₂, T₃, mem_front]
    have hQ4 : ∀ {i : Fin (k + 5)}, i ∈ Q → 4 ≤ i.val := fun hi ↦ mem_tail.1 (hQ hi)
    have hsub : ∀ {V : Finset (Fin (k + 5))}, V ⊆ T₃ → V ⊆ front k ∪ Q := fun h ↦
      h.trans (Finset.union_comm _ _).le
    have hT₁ : T₁ ⊆ T₃ := fun i hi ↦ hmem.2.2.2 ((hmem.1.1 hi).imp id And.left)
    have hT₂ : T₂ ⊆ T₃ := fun i hi ↦ hmem.2.2.2 ((hmem.2.1.1 hi).imp id And.left)
    have hbase : ∀ (T : Finset (Fin (k + 5))), T ⊆ T₃ →
        (∀ i ∈ T, i.val = 1 → ∀ j ∈ T, j.val ≠ 0 ∧ j.val ≠ 2) → T ∈ base 𝓤 := fun T hT h ↦
      mem_base_of_subset hQU (hsub hT) fun i hi j hj h' ↦ h i hi h' j hj
    have hfacet : ∀ (T : Finset (Fin (k + 5))), T ⊆ T₃ → ∀ i ∈ Q, T.erase i ∈ over s := by
      intro T hT i hi
      refine ⟨Q.erase i, ?_, fun l hl ↦ ?_⟩
      · rcases Finset.mem_insert.1 (hlow (Finset.erase_subset i Q) (Finset.mem_insert_self Q s))
          with h | h
        · exact absurd (by rw [h]; exact hi) (Finset.notMem_erase i Q)
        · exact h
      · obtain ⟨hli, hl⟩ := Finset.mem_erase.1 hl
        rcases Finset.mem_union.1 (hsub hT hl) with hl | hl
        · exact Finset.mem_union_left _ hl
        · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hli, hl⟩)
    have hnot : ∀ (V : Finset (Fin (k + 5))), Q ⊆ V → (∃ i ∈ V, i.val = 1) →
        (∃ j ∈ V, j.val = 0 ∨ j.val = 2) → V ∉ base 𝓤 ⊔ over s := fun V hV h₁ h₀ h ↦ by
      rcases h with h | h
      · exact notMem_base ⟨q, hV hq, hq4⟩ h₁ h₀ h
      · exact notMem_over hQ hV (fun R hR hQR ↦ hQs (hs hQR hR)) h
    let v₀ : Fin (k + 5) := ⟨0, by omega⟩
    let v₁ : Fin (k + 5) := ⟨1, by omega⟩
    let v₂ : Fin (k + 5) := ⟨2, by omega⟩
    let v₃ : Fin (k + 5) := ⟨3, by omega⟩
    have hne : ∀ {i : Fin (k + 5)}, i ∈ Q → ∀ {j : Fin (k + 5)}, j.val < 4 → i ≠ j :=
      fun hi _ hj h ↦ by
        have := hQ4 hi
        omega
    obtain ⟨φ₁, hφ₁, hφ₁F⟩ := exists_lift_insertFace (base 𝓤 ⊔ over s) T₁ (j := v₃)
      (hmem.1.2 (by simp [v₃])) ⟨v₁, hmem.1.2 (by simp [v₁]), by simp [v₁, v₃, Fin.lt_def]⟩
      ⟨q, hmem.1.2 (Or.inl hq), by simp [v₃, Fin.lt_def]; omega⟩
      (hnot _ (fun i hi ↦ Finset.mem_erase.2 ⟨hne hi (by simp [v₃]), hmem.1.2 (Or.inl hi)⟩)
        ⟨v₁, by simp [hmem.1, v₁, v₃, Fin.ext_iff], rfl⟩
        ⟨v₂, by simp [hmem.1, v₂, v₃, Fin.ext_iff], Or.inr rfl⟩)
      (fun i hi hij ↦ by
        by_cases hiQ : i ∈ Q
        · exact Or.inr (hfacet T₁ hT₁ i hiQ)
        refine Or.inl (hbase _ ((Finset.erase_subset _ _).trans hT₁) fun a ha ha₁ b hb ↦ ?_)
        obtain ⟨ha, ha'⟩ := Finset.mem_erase.1 ha
        obtain ⟨hb, hb'⟩ := Finset.mem_erase.1 hb
        rw [hmem.1] at hi hb'
        simp only [hiQ, false_or] at hi
        rw [ne_eq, Fin.ext_iff] at hij ha hb
        rcases hb' with hb' | hb'
        · have := hQ4 hb'
          omega
        · simp only [v₃] at hij
          omega)
      φ v hφF
    have hφ₁' := hφ.of_comp le_sup_left le_sup_left hφ₁
    obtain ⟨φ₂, hφ₂, hφ₂F⟩ := exists_lift_insertFace (base 𝓤 ⊔ over s ⊔ LowerSet.Iic T₁) T₂
      (j := v₂)
      (hmem.2.1.2 (by simp [v₂])) ⟨v₁, hmem.2.1.2 (by simp [v₁]), by simp [v₁, v₂, Fin.lt_def]⟩
      ⟨q, hmem.2.1.2 (Or.inl hq), by simp [v₂, Fin.lt_def]; omega⟩
      (fun h ↦ by
        rcases h with h | h
        · exact hnot _ (fun i hi ↦ Finset.mem_erase.2 ⟨hne hi (by simp [v₂]),
            hmem.2.1.2 (Or.inl hi)⟩) ⟨v₁, by simp [hmem.2.1, v₁, v₂, Fin.ext_iff], rfl⟩
            ⟨v₀, by simp [hmem.2.1, v₀, v₂, Fin.ext_iff], Or.inl rfl⟩ h
        · have := hmem.1.1 (h (show v₀ ∈ T₂.erase v₂ by simp [hmem.2.1, v₀, v₂, Fin.ext_iff]))
          rcases this with h' | h'
          · exact hne h' (show v₀.val < 4 by simp [v₀]) rfl
          · exact h'.2 rfl)
      (fun i hi hij ↦ by
        by_cases hiQ : i ∈ Q
        · exact Or.inl (Or.inr (hfacet T₂ hT₂ i hiQ))
        rw [hmem.2.1] at hi
        simp only [hiQ, false_or] at hi
        rw [ne_eq, Fin.ext_iff] at hij
        simp only [v₂] at hij
        by_cases hi₀ : i.val = 0
        · refine Or.inr fun a ha ↦ hmem.1.2 ?_
          obtain ⟨ha, ha'⟩ := Finset.mem_erase.1 ha
          rw [ne_eq, Fin.ext_iff] at ha
          exact (hmem.2.1.1 ha').imp id fun h ↦ ⟨h.1, by omega⟩
        · refine Or.inl (Or.inl (hbase _ ((Finset.erase_subset _ _).trans hT₂)
            fun a ha ha₁ b hb ↦ ?_))
          obtain ⟨ha, -⟩ := Finset.mem_erase.1 ha
          rw [ne_eq, Fin.ext_iff] at ha
          omega)
      φ₁ v hφ₁F
    have hφ₂' := hφ₁'.of_comp le_sup_left (le_sup_left.trans le_sup_left) hφ₂
    obtain ⟨φ₃, hφ₃, hφ₃F⟩ := exists_lift_insertFace
      (base 𝓤 ⊔ over s ⊔ LowerSet.Iic T₁ ⊔ LowerSet.Iic T₂) T₃ (j := v₂)
      (hmem.2.2.2 (by simp [v₂])) ⟨v₁, hmem.2.2.2 (by simp [v₁]), by simp [v₁, v₂, Fin.lt_def]⟩
      ⟨q, hmem.2.2.2 (Or.inl hq), by simp [v₂, Fin.lt_def]; omega⟩
      (fun h ↦ by
        have h₀ : v₀ ∈ T₃.erase v₂ := by simp [hmem.2.2, v₀, v₂, Fin.ext_iff]
        have h₃ : v₃ ∈ T₃.erase v₂ := by simp [hmem.2.2, v₃, v₂, Fin.ext_iff]
        rcases h with (h | h) | h
        · exact hnot _ (fun i hi ↦ Finset.mem_erase.2 ⟨hne hi (by simp [v₂]),
            hmem.2.2.2 (Or.inl hi)⟩) ⟨v₁, by simp [hmem.2.2, v₁, v₂, Fin.ext_iff], rfl⟩
            ⟨v₀, h₀, Or.inl rfl⟩ h
        · rcases hmem.1.1 (h h₀) with h' | h'
          · exact hne h' (show v₀.val < 4 by simp [v₀]) rfl
          · exact h'.2 rfl
        · rcases hmem.2.1.1 (h h₃) with h' | h'
          · exact hne h' (show v₃.val < 4 by simp [v₃]) rfl
          · exact h'.2 rfl)
      (fun i hi hij ↦ by
        by_cases hiQ : i ∈ Q
        · exact Or.inl (Or.inl (Or.inr (hfacet T₃ subset_rfl i hiQ)))
        rw [hmem.2.2] at hi
        simp only [hiQ, false_or] at hi
        rw [ne_eq, Fin.ext_iff] at hij
        simp only [v₂] at hij
        by_cases hi₀ : i.val = 0
        · refine Or.inl (Or.inr fun a ha ↦ hmem.1.2 ?_)
          obtain ⟨ha, ha'⟩ := Finset.mem_erase.1 ha
          rw [ne_eq, Fin.ext_iff] at ha
          exact (hmem.2.2.1 ha').imp id fun h ↦ ⟨h, by omega⟩
        by_cases hi₃ : i.val = 3
        · refine Or.inr fun a ha ↦ hmem.2.1.2 ?_
          obtain ⟨ha, ha'⟩ := Finset.mem_erase.1 ha
          rw [ne_eq, Fin.ext_iff] at ha
          exact (hmem.2.2.1 ha').imp id fun h ↦ ⟨h, by omega⟩
        · refine Or.inl (Or.inl (Or.inl (hbase _ (Finset.erase_subset _ _) fun a ha ha₁ b hb ↦ ?_)))
          obtain ⟨ha, -⟩ := Finset.mem_erase.1 ha
          rw [ne_eq, Fin.ext_iff] at ha
          omega)
      φ₂ v hφ₂F
    have hφ₃' := hφ₂'.of_comp le_sup_left
      (le_sup_left.trans (le_sup_left.trans le_sup_left)) hφ₃
    have hle : base 𝓤 ⊔ over (insert Q s) ≤
        base 𝓤 ⊔ over s ⊔ LowerSet.Iic T₁ ⊔ LowerSet.Iic T₂ ⊔ LowerSet.Iic T₃ := by
      refine sup_le (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
        fun V hV ↦ ?_
      obtain ⟨R, hR, hV⟩ := hV
      rcases Finset.mem_insert.1 hR with rfl | hR
      · exact Or.inr (hV.trans (Finset.union_comm _ _).le)
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨R, hR, hV⟩)))
    exact ⟨Subcomplex.homOfLE (ofVertices_mono hle) ≫ φ₃,
      ⟨fun m x hx ↦ hφ₃'.1 m x (hle hx), fun m x hx ↦ hφ₃'.2 m x (hle hx)⟩,
      by rw [Category.assoc, hφ₃F]; rfl⟩

end SpecialHorn

end SSet
