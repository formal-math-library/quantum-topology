import Canon.Other.Proofs.Knot.Tangle.ArcDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SurfaceCycles

/-!
# Regions by potentials

On pieces each of which lies on a sphere, a labelling of corners by regions is a tree exactly when
every cycle of arcs modulo two, with any value on each closed arc, bounds a set of regions that is
unique up to taking the complement.
-/

namespace Canon.RegionTree

open Module Function SurfaceMap

variable {H : Type} [Fintype H] [DecidableEq H] {V : Type} [Fintype V] [DecidableEq V]
  {α σ : H → H} {v : H → V}

omit [Fintype V] in
/-- On pieces that lie on spheres the cycles and the pieces count the faces. -/
theorem finrank_cycles_add_numPieces (hα : α.Involutive) (hσ : σ.Injective)
    (hvσ : ∀ x, v (σ x) = v x)
    (hpot : ∀ g : H → ZMod 2, (∀ x, g (α x) = g x) → (∀ w, ∑ x with v x = w, g x = 0) →
      ∃ F : H → ZMod 2, (∀ x, F (σ x) = F x + g x) ∧ ∀ x, F (α x) = F x + g x) :
    finrank (ZMod 2) (edgeChains α ⊓ LinearMap.ker (vertexSum v) : Submodule _ (H → ZMod 2)) +
      numPieces α σ = numFaces α σ := by
  classical
  set Z := edgeChains α ⊓ LinearMap.ker (vertexSum v)
  have heq : LinearMap.range (faceBoundary α σ) = Z := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      exact faceBoundary_mem_cycles hα hσ hvσ f
    · intro g hg
      obtain ⟨F, hturn, hedge⟩ := hpot g hg.1 (congrFun hg.2)
      have hF : generatedSetoid (σ ∘ α) id ≤ Setoid.ker F := by
        refine Setoid.eqvGen_le ?_
        rintro x y (rfl | rfl)
        · show F x = F (σ (α x))
          rw [hturn, hedge, hg.1 x, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · rfl
      refine ⟨Quotient.lift F fun _ _ h => hF h, funext fun x => ?_⟩
      show F x + F (σ x) = g x
      rw [hturn, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hfp : generatedSetoid (σ ∘ α) id ≤ generatedSetoid α σ := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact .trans _ _ _ (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inr rfl))
    · exact .refl _
  let P : (Quotient (generatedSetoid α σ) → ZMod 2) →ₗ[ZMod 2]
      (Quotient (generatedSetoid (σ ∘ α) id) → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) (Quotient.map' id hfp)
  have hP : Injective P := LinearMap.funLeft_injective_of_surjective _ _ _ fun q =>
    Quotient.inductionOn' q fun x => ⟨Quotient.mk'' x, rfl⟩
  have hle : LinearMap.range P ≤ LinearMap.ker (faceBoundary α σ) := by
    rintro _ ⟨f, rfl⟩
    refine funext fun x => ?_
    show f (Quotient.mk'' x) + f (Quotient.mk'' (σ x)) = 0
    exact CharTwo.add_eq_zero.2 (congrArg f (Quotient.sound' (.rel _ _ (Or.inr rfl))))
  have h₁ := LinearMap.finrank_range_add_finrank_ker (faceBoundary α σ)
  rw [heq, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h₁
  have h₂ := (LinearMap.finrank_range_of_inj hP).symm.le.trans (Submodule.finrank_mono hle)
  rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h₂
  have h₃ := numFaces_le (α := α) (σ := σ)
  rw [heq] at h₃
  rw [numPieces, numFaces, numClassesUnder_eq_card_quotient (f := fun x => σ (α x))
      (hσ.comp hα.injective) injective_id,
    numClassesUnder_eq_card_quotient hα.injective hσ]
  change _ + _ = Nat.card (Quotient (generatedSetoid (σ ∘ α) id))
  omega

/-- The jump of a set of regions across arcs and closed arcs. -/
def regionBoundary {c R : ℕ} (σ : H → H) (region : H → Fin R)
    (circleRegion : Fin c → Bool → Fin R) :
    (Fin R → ZMod 2) →ₗ[ZMod 2] (H → ZMod 2) × (Fin c → ZMod 2) where
  toFun f := (fun x => f (region x) + f (region (σ x)),
    fun i => f (circleRegion i false) + f (circleRegion i true))
  map_add' f g := by refine Prod.ext (funext fun x => ?_) (funext fun i => ?_) <;> simp <;> ring
  map_smul' a f := by
    refine Prod.ext (funext fun x => ?_) (funext fun i => ?_) <;> simp [mul_add]

omit [Fintype V] [DecidableEq V] in
/-- A tree has a region. -/
theorem pos_of_isTree {c R : ℕ} {region : H → Fin R} {circleRegion : Fin c → Bool → Fin R}
    (h : IsTree α σ c region circleRegion) : 0 < R := by
  rcases Nat.eq_zero_or_pos R with rfl | h'
  · have hH : IsEmpty H := ⟨fun x => (region x).elim0⟩
    obtain rfl : c = 0 := by
      rcases Nat.eq_zero_or_pos c with h' | h'
      · exact h'
      · exact (circleRegion ⟨0, h'⟩ false).elim0
    simpa [numPieces, numFaces, numClassesUnder] using h.2.1
  · exact h'

omit [Fintype V] in
/-- The labelling is a tree exactly when sets of regions without boundary are empty or all and
every cycle with values on the closed arcs is a boundary. -/
theorem isTree_iff (hα : α.Involutive) (hσ : σ.Injective) (hvσ : ∀ x, v (σ x) = v x)
    (hpot : ∀ g : H → ZMod 2, (∀ x, g (α x) = g x) → (∀ w, ∑ x with v x = w, g x = 0) →
      ∃ F : H → ZMod 2, (∀ x, F (σ x) = F x + g x) ∧ ∀ x, F (α x) = F x + g x)
    {c R : ℕ} (region : H → Fin R) (circleRegion : Fin c → Bool → Fin R) :
    IsTree α σ c region circleRegion ↔
      (∀ x, region (σ (α x)) = region x) ∧ 0 < R ∧
      (∀ f : Fin R → ZMod 2, (∀ x, f (region x) = f (region (σ x))) →
        (∀ i, f (circleRegion i false) = f (circleRegion i true)) → ∀ a b, f a = f b) ∧
      ∀ (g : H → ZMod 2) (w : Fin c → ZMod 2), (∀ x, g (α x) = g x) →
        (∀ u, ∑ x with v x = u, g x = 0) →
        ∃ f : Fin R → ZMod 2, (∀ x, f (region x) + f (region (σ x)) = g x) ∧
          ∀ i, f (circleRegion i false) + f (circleRegion i true) = w i := by
  classical
  set Z := edgeChains α ⊓ LinearMap.ker (vertexSum v)
  set L := regionBoundary σ region circleRegion
  have hfin : finrank (ZMod 2) Z + numPieces α σ = numFaces α σ :=
    finrank_cycles_add_numPieces hα hσ hvσ hpot
  have hbool : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  -- boundaries are cycles
  have hle (hface : ∀ x, region (σ (α x)) = region x) :
      LinearMap.range L ≤ Z.prod ⊤ := by
    rintro _ ⟨f, rfl⟩
    let F : Quotient (generatedSetoid (σ ∘ α) id) → ZMod 2 :=
      Quotient.lift (fun x => f (region x)) fun _ _ h =>
        (Setoid.eqvGen_le (s := Setoid.ker fun x => f (region x)) (by
          rintro x y (rfl | rfl)
          · exact (congrArg f (hface x)).symm
          · rfl) h)
    exact ⟨faceBoundary_mem_cycles hα hσ hvσ F, Submodule.mem_top⟩
  -- when only constants have no boundary, that is one dimension less
  have hrank (hR : 0 < R) (hconn : ∀ f : Fin R → ZMod 2, (∀ x, f (region x) = f (region (σ x))) →
      (∀ i, f (circleRegion i false) = f (circleRegion i true)) → ∀ a b, f a = f b) :
      finrank (ZMod 2) (LinearMap.range L) + 1 = R := by
    have hker : LinearMap.ker L = Submodule.span (ZMod 2) {fun _ => 1} := by
      ext f
      rw [Submodule.mem_span_singleton, LinearMap.mem_ker]
      constructor
      · intro hf
        refine ⟨f ⟨0, hR⟩, funext fun a => ?_⟩
        simp [hconn f (fun x => CharTwo.add_eq_zero.1 (congrFun (congrArg Prod.fst hf) x))
          (fun i => CharTwo.add_eq_zero.1 (congrFun (congrArg Prod.snd hf) i)) a ⟨0, hR⟩]
      · rintro ⟨a, rfl⟩
        refine Prod.ext (funext fun x => ?_) (funext fun i => ?_) <;>
          exact CharTwo.add_self_eq_zero _
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hker, finrank_span_singleton (fun h => one_ne_zero (congrFun h ⟨0, hR⟩)),
      finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h
  have hprod : finrank (ZMod 2) (Z.prod (⊤ : Submodule (ZMod 2) (Fin c → ZMod 2))) =
      finrank (ZMod 2) Z + c := by
    have h : finrank (ZMod 2) (LinearMap.range
        (Z.subtype.prodMap (⊤ : Submodule (ZMod 2) (Fin c → ZMod 2)).subtype)) =
        finrank (ZMod 2) (Z × (⊤ : Submodule (ZMod 2) (Fin c → ZMod 2))) :=
      LinearMap.finrank_range_of_inj (Z.injective_subtype.prodMap (Submodule.injective_subtype _))
    rw [LinearMap.range_prodMap, Submodule.range_subtype, Submodule.range_subtype, finrank_prod,
      finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h
  constructor
  · rintro ⟨hface, hcount, hconn⟩
    have hconn' : ∀ f : Fin R → ZMod 2, (∀ x, f (region x) = f (region (σ x))) →
        (∀ i, f (circleRegion i false) = f (circleRegion i true)) → ∀ a b, f a = f b := by
      intro f h₁ h₂ a b
      have := hconn (fun r => decide (f r = 1)) (fun x => by simp [h₁ x]) (fun i => by simp [h₂ i]) a b
      rcases hbool (f a) with ha | ha <;> rcases hbool (f b) with hb | hb <;> simp_all
    have hR : 0 < R := pos_of_isTree ⟨hface, hcount, hconn⟩
    refine ⟨hface, hR, hconn', fun g w hg hcyc => ?_⟩
    have heq : LinearMap.range L = Z.prod ⊤ :=
      Submodule.eq_of_le_of_finrank_le (hle hface) (by
        have := hrank hR hconn'
        rw [hprod]
        omega)
    have hmem : (g, w) ∈ LinearMap.range L :=
      heq ▸ ⟨⟨hg, funext hcyc⟩, Submodule.mem_top⟩
    obtain ⟨f, hf⟩ := hmem
    exact ⟨f, congrFun (congrArg Prod.fst hf), congrFun (congrArg Prod.snd hf)⟩
  · rintro ⟨hface, hR, hconn, hsurj⟩
    refine ⟨hface, ?_, fun F h₁ h₂ a b => ?_⟩
    · have heq : LinearMap.range L = Z.prod ⊤ := by
        refine le_antisymm (hle hface) ?_
        rintro ⟨g, w⟩ ⟨⟨hg, hcyc⟩, -⟩
        obtain ⟨f, h₁, h₂⟩ := hsurj g w hg (congrFun hcyc)
        exact ⟨f, Prod.ext (funext h₁) (funext h₂)⟩
      have := hrank hR hconn
      rw [heq, hprod] at this
      omega
    · have := hconn (fun r => if F r then 1 else 0) (fun x => by simp [h₁ x])
        (fun i => by simp [h₂ i]) a b
      revert this
      cases F a <;> cases F b <;> simp

/-- A tree of regions has no region without a corner or side, unless it has only one. -/
theorem region_hit {c R : ℕ} {region : H → Fin R} {circleRegion : Fin c → Bool → Fin R}
    (h : IsTree α σ c region circleRegion) (r : Fin R) :
    (∃ x, region x = r) ∨ (∃ i s, circleRegion i s = r) ∨ R = 1 := by
  by_contra hc
  simp only [not_or, not_exists] at hc
  obtain ⟨h₁, h₂, hR⟩ := hc
  have key := h.2.2 (fun q => decide (q = r)) (fun x => by simp [h₁ x, h₁ (σ x)])
    (fun i => by simp [h₂ i])
  have hall : ∀ q, q = r := fun q => by simpa using key q r
  refine hR (le_antisymm ?_ r.pos)
  by_contra hlt
  exact absurd ((hall ⟨0, by omega⟩).trans (hall ⟨1, by omega⟩).symm) (by simp)

omit [Fintype V] [DecidableEq V] in
/-- Pieces and closed arcs can be drawn side by side: some tree of regions exists. -/
theorem exists_regionTree (hα : α.Injective) (hσ : σ.Injective) (E : Type) (c : ℕ) :
    Nonempty (RegionTree α σ E c) := by
  classical
  let faces := generatedSetoid (σ ∘ α) id
  let pieces := generatedSetoid α σ
  have hfp : faces ≤ pieces := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact .trans _ _ _ (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inr rfl))
    · exact .refl _
  -- the face of each piece that looks outwards
  let outer : Quotient pieces → Quotient faces := fun q => Quotient.mk _ q.out
  have houter : Injective outer := fun p q h => by
    rw [← p.out_eq, ← q.out_eq]
    exact Quotient.sound (hfp (Quotient.exact h))
  let S := Option ({f : Quotient faces // f ∉ Set.range outer} ⊕ Fin c)
  let num := Fintype.equivFin S
  let inside : Quotient faces → S := fun f =>
    if h : f ∈ Set.range outer then none else some (.inl ⟨f, h⟩)
  refine ⟨RegionTree.mk (Fintype.card S) (fun x => num (inside (Quotient.mk _ x)))
    (fun _ => num none) (fun i s => num (if s then some (.inr i) else none)) ⟨fun x => ?_, ?_, ?_⟩⟩
  · exact congrArg (fun f => num (inside f))
      (Quotient.sound (.symm _ _ (.rel _ _ (Or.inl rfl))))
  · rw [numFaces, numPieces, numClassesUnder_eq_card_quotient (f := fun x => σ (α x))
        (hσ.comp hα) injective_id, numClassesUnder_eq_card_quotient hα hσ]
    change Nat.card (Quotient faces) + _ + _ = Nat.card (Quotient pieces) + _ + _
    have h : Fintype.card {f : Quotient faces // f ∈ Set.range outer} =
        Fintype.card (Quotient pieces) :=
      (Fintype.card_congr (Equiv.ofInjective outer houter)).symm
    have h' := Fintype.card_subtype_compl (fun f : Quotient faces => f ∈ Set.range outer)
    have h'' := Fintype.card_subtype_le (fun f : Quotient faces => f ∈ Set.range outer)
    simp only [S, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
      Nat.card_eq_fintype_card]
    omega
  · intro F hF hc
    have hpiece : pieces ≤ Setoid.ker fun x => F (num (inside (Quotient.mk _ x))) := by
      refine Setoid.eqvGen_le ?_
      rintro x y (rfl | rfl)
      · show F _ = F _
        rw [hF (α x)]
        exact congrArg (fun f => F (num (inside f))) (Quotient.sound (.rel _ _ (Or.inl rfl)))
      · exact hF x
    suffices key : ∀ r, F r = F (num none) from fun a b => (key a).trans (key b).symm
    intro r
    obtain ⟨u, rfl⟩ := num.surjective r
    rcases u with _ | ⟨⟨f, hf⟩⟩ | i
    · rfl
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep f
      have hin : inside (Quotient.mk _ x) = some (.inl ⟨_, hf⟩) := dif_neg hf
      rw [← hin]
      let q : Quotient pieces := Quotient.mk _ x
      have := hpiece (Quotient.exact q.out_eq.symm : pieces x q.out)
      refine this.trans ?_
      show F (num (inside (outer q))) = _
      exact congrArg (fun u => F (num u)) (dif_pos ⟨q, rfl⟩)
    · simpa using (hc i).symm

omit [Fintype V] [DecidableEq V] in
/-- One piece alone is drawn in one way only: its regions are its faces. -/
theorem exists_relabelling_of_numPieces_eq_one (hα : α.Injective) (hσ : σ.Injective)
    (h1 : numPieces α σ = 1) {E : Type} [IsEmpty E] (t t' : RegionTree α σ E 0) :
    ∃ ρ σ' flip, t.IsRelabelling t' ρ σ' flip := by
  classical
  let faces := generatedSetoid (σ ∘ α) id
  have lift : ∀ u : RegionTree α σ E 0, ∃ g : Quotient faces → Fin u.numRegions,
      Bijective g ∧ ∀ x, g (Quotient.mk _ x) = u.region x := by
    intro u
    have hwd : faces ≤ Setoid.ker u.region := by
      refine Setoid.eqvGen_le ?_
      rintro x y (rfl | rfl)
      · exact (u.isTree.1 x).symm
      · rfl
    have hcard : Nat.card (Quotient faces) = u.numRegions := by
      have h := u.isTree.2.1
      rw [h1, numFaces, numClassesUnder_eq_card_quotient (f := fun x => σ (α x)) (hσ.comp hα)
        injective_id] at h
      change Nat.card (Quotient faces) + _ + _ = _ at h
      omega
    let g : Quotient faces → Fin u.numRegions := Quotient.lift u.region fun _ _ h => hwd h
    have hsurj : Surjective g := fun r => by
      rcases region_hit u.isTree r with ⟨x, rfl⟩ | ⟨i, -⟩ | hR
      · exact ⟨Quotient.mk _ x, rfl⟩
      · exact i.elim0
      · obtain ⟨q⟩ : Nonempty (Quotient faces) :=
          (Nat.card_pos_iff.1 (by rw [hcard, hR]; exact Nat.one_pos)).1
        exact ⟨q, Fin.ext (by have := r.isLt; have := (g q).isLt; omega)⟩
    exact ⟨g, (Nat.bijective_iff_surjective_and_card g).2 ⟨hsurj, by rw [Nat.card_fin, hcard]⟩, fun x => rfl⟩
  obtain ⟨g, hg, hgr⟩ := lift t
  obtain ⟨g', hg', hgr'⟩ := lift t'
  refine ⟨(Equiv.ofBijective g hg).symm.trans (Equiv.ofBijective g' hg'), .refl _, fun i => i.elim0,
    fun x => ?_, fun b => isEmptyElim b, fun i => i.elim0⟩
  rw [← hgr, ← hgr', Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply]
  rfl

end Canon.RegionTree
