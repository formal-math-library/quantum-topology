import Canon.Other.Proofs.HigherCategory.Morita.RelativeTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCylinder

/-!
# Cellular maps restricted to an interval of values

A cellular map into `k` restricts, in one direction, to the interval of vertices with values in a
convex set, universally among the cellular maps over it with values there. Restriction is inert, so
it sends cells to cells injectively.

## Main results

* `Canon.MultiSimplex.exists_restriction`
* `Canon.MultiSimplex.eq_eqToHom_of_isIso`
* `Canon.MultiSimplex.cellMap_cellImage`
-/

open CategoryTheory Opposite Simplicial

namespace Canon.MultiSimplex

variable {n : ℕ} {k l : MultiSimplex n}

/-- The only isomorphisms of multi-simplices are identities. -/
theorem eq_eqToHom_of_isIso (f : k ⟶ l) [IsIso f] : ∃ h : k = l, f = eqToHom h := by
  obtain rfl : k = l := funext fun i ↦ SimplexCategory.skeletal
    ⟨(Pi.eval (fun _ : Fin n ↦ SimplexCategory) i).mapIso (asIso f)⟩
  refine ⟨rfl, funext fun i ↦ ?_⟩
  have : IsIso (f i) :=
    inferInstanceAs (IsIso ((Pi.eval (fun _ : Fin n ↦ SimplexCategory) i).map f))
  exact SimplexCategory.eq_id_of_isIso (f i)

/-- An inert map is a translation. -/
theorem IsInert.apply_eq {g : l ⟶ k} (hg : IsInert g) (i : Fin n) (t : Fin ((l i).len + 1)) :
    ((g i).toOrderHom t : ℕ) = (g i).toOrderHom 0 + t := by
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih => rw [hg i t, ih, Fin.val_succ, Fin.val_castSucc]; omega

/-- Inert maps are monomorphisms. -/
theorem IsInert.cancel {g : l ⟶ k} (hg : IsInert g) {m : MultiSimplex n} {u v : m ⟶ l}
    (e : u ≫ g = v ≫ g) : u = v :=
  funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ Fin.ext (by
    have h : ((g i).toOrderHom ((u i).toOrderHom t) : ℕ) = (g i).toOrderHom ((v i).toOrderHom t) :=
      congrArg (fun f : m ⟶ k ↦ ((f i).toOrderHom t : ℕ)) e
    rw [hg.apply_eq i ((u i).toOrderHom t), hg.apply_eq i ((v i).toOrderHom t)] at h
    omega)))

/-- Composites of inert maps are inert. -/
theorem IsInert.comp {g : l ⟶ k} {p : MultiSimplex n} {h : k ⟶ p} (hg : IsInert g)
    (hh : IsInert h) : IsInert (g ≫ h) := fun j t ↦ by
  show ((h j).toOrderHom ((g j).toOrderHom t.succ) : ℕ) =
    (h j).toOrderHom ((g j).toOrderHom t.castSucc) + 1
  rw [hh.apply_eq j ((g j).toOrderHom t.succ), hh.apply_eq j ((g j).toOrderHom t.castSucc), hg j t]
  omega

/-- A map whose composite with an inert map is inert is inert. -/
theorem IsInert.of_comp {g : l ⟶ k} {p : MultiSimplex n} {h : k ⟶ p} (hh : IsInert h)
    (hgh : IsInert (g ≫ h)) : IsInert g := fun j t ↦ by
  have h₁ : ((h j).toOrderHom ((g j).toOrderHom t.succ) : ℕ) =
      (h j).toOrderHom ((g j).toOrderHom t.castSucc) + 1 := hgh j t
  rw [hh.apply_eq j ((g j).toOrderHom t.succ), hh.apply_eq j ((g j).toOrderHom t.castSucc)] at h₁
  omega

/-- The cell into which an inert map sends a cell. -/
def cellImage {g : l ⟶ k} (hg : IsInert g) (d : Cell l) : Cell k := fun i ↦
  ⟨(g i).toOrderHom (d i).castSucc, by
    have := ((g i).toOrderHom (d i).succ).isLt
    have := hg i (d i)
    omega⟩

@[simp]
theorem cellMap_cellImage {g : l ⟶ k} (hg : IsInert g) (d : Cell l) :
    cellMap d ≫ g = cellMap (cellImage hg d) := by
  refine funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ Fin.ext ?_))
  match t with
  | 0 => rfl
  | 1 => exact hg i (d i)

theorem cellImage_injective {g : l ⟶ k} (hg : IsInert g) : Function.Injective (cellImage hg) :=
  fun d d' e ↦ funext fun i ↦ Fin.ext (by
    have h : ((g i).toOrderHom (d i).castSucc : ℕ) = (g i).toOrderHom (d' i).castSucc :=
      congrArg (fun c : Cell k ↦ (c i : ℕ)) e
    rw [hg.apply_eq i (d i).castSucc, hg.apply_eq i (d' i).castSucc] at h
    simpa using h)

/-- A cell factoring through an inert map is the image of a cell. -/
theorem exists_cellImage_eq {g : l ⟶ k} (hg : IsInert g) {c : Cell k} {e : one n ⟶ l}
    (he : e ≫ g = cellMap c) : ∃ d, cellImage hg d = c := by
  have h := fun i (t : Fin 2) ↦ congrArg (fun f : one n ⟶ k ↦ ((f i).toOrderHom t : ℕ)) he
  have h₀ : ∀ i, ((g i).toOrderHom ((e i).toOrderHom 0) : ℕ) = (c i : ℕ) := fun i ↦ h i 0
  have h₁ : ∀ i, ((g i).toOrderHom ((e i).toOrderHom 1) : ℕ) = (c i : ℕ) + 1 := fun i ↦ h i 1
  have hlt : ∀ i, ((e i).toOrderHom 0 : ℕ) < (l i).len := fun i ↦ by
    have := h₀ i; have := h₁ i
    have := hg.apply_eq i ((e i).toOrderHom 0)
    have := hg.apply_eq i ((e i).toOrderHom 1)
    have := ((e i).toOrderHom 1).isLt
    omega
  exact ⟨fun i ↦ ⟨_, hlt i⟩, funext fun i ↦ Fin.ext (h₀ i)⟩

/-- A cellular map into `k` has its values in direction `i` in a set. -/
def ValuesIn (i : Fin n) (J : Set (Fin ((k i).len + 1))) (ψ : CellularOver k) : Prop :=
  ∀ t, (ψ.obj.hom i).toOrderHom t ∈ J

variable {i : Fin n} {J : Set (Fin ((k i).len + 1))}

/-- Over a cellular map with values in a set only such maps lie. -/
theorem ValuesIn.of_hom {ψ χ : CellularOver k} (f : χ ⟶ ψ) (h : ValuesIn i J ψ) :
    ValuesIn i J χ := fun t ↦ by
  have := h ((f.hom.left i).toOrderHom t)
  rw [← Over.w f.hom]
  exact this

/-- A cellular map with a value in a convex set restricts to the vertices with values there,
universally among the maps over it with values there. -/
theorem exists_restriction (hJ : J.OrdConnected) (ψ : CellularOver k)
    (h : ∃ t, (ψ.obj.hom i).toOrderHom t ∈ J) :
    ∃ (L : CellularOver k) (ι : L ⟶ ψ), ValuesIn i J L ∧ IsInert ι.hom.left ∧
      ∀ z, ValuesIn i J z → Function.Bijective fun g : z ⟶ L ↦ g ≫ ι := by
  classical
  let s := Finset.univ.filter fun t ↦ (ψ.obj.hom i).toOrderHom t ∈ J
  have hs : s.Nonempty := h.elim fun t ht ↦ ⟨t, by simp [s, ht]⟩
  have hmem : ∀ {t}, t ∈ s ↔ (ψ.obj.hom i).toOrderHom t ∈ J := fun {t} ↦ by simp [s]
  let g : one n ⟶ ψ.obj.left := Function.update (endsMap ψ.obj.left) i
    (SimplexCategory.mkOfLe (s.min' hs) (s.max' hs) (s.min'_le _ (s.max'_mem hs)))
  have g₀ : (g i).toOrderHom 0 = s.min' hs ∧ (g i).toOrderHom (Fin.last _) = s.max' hs := by
    simp only [g, Function.update_self]
    exact ⟨rfl, rfl⟩
  let L : CellularOver k :=
    ⟨Over.mk (spanIncl g ≫ ψ.obj.hom), isCellular_comp (isInert_spanIncl g) ψ.property⟩
  let ι : L ⟶ ψ := ObjectProperty.homMk (Over.homMk (spanIncl g) rfl)
  refine ⟨L, ι, fun t ↦ ?_, isInert_spanIncl g, fun z hz ↦ ⟨fun a b e ↦ ?_, fun f ↦ ?_⟩⟩
  · refine hJ.out (hmem.1 (s.min'_mem hs)) (hmem.1 (s.max'_mem hs))
      ⟨(ψ.obj.hom i).toOrderHom.monotone (Fin.le_def.2 ?_),
        (ψ.obj.hom i).toOrderHom.monotone (Fin.le_def.2 ?_)⟩
    · show (s.min' hs : ℕ) ≤ (g i).toOrderHom 0 + (t : ℕ)
      rw [g₀.1]
      omega
    · show ((g i).toOrderHom 0 : ℕ) + (t : ℕ) ≤ s.max' hs
      have : (t : ℕ) < ((g i).toOrderHom (Fin.last _) : ℕ) - (g i).toOrderHom 0 + 1 := t.isLt
      have hle := Fin.le_def.1 (s.min'_le _ (s.max'_mem hs))
      rw [g₀.1, g₀.2] at this
      rw [g₀.1]
      omega
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (comp_spanIncl_cancel (congrArg (fun f ↦ f.hom.left) e)))
  · have hf : ∀ t, (f.hom.left i).toOrderHom t ∈ s := fun t ↦ by
      refine hmem.2 ?_
      have := hz t
      rw [← Over.w f.hom] at this
      exact this
    have hout : ∀ j, j ≠ i → g j = endsMap ψ.obj.left j := fun j hj ↦
      Function.update_of_ne hj _ _
    obtain ⟨v, hv⟩ := exists_comp_spanIncl g f.hom.left (fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · rw [g₀.1]; exact s.min'_le _ (hf 0)
      · rw [hout j hj]; exact Fin.zero_le _) (fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · rw [g₀.2]; exact s.le_max' _ (hf _)
      · rw [hout j hj]; exact Fin.le_last _)
    refine ⟨ObjectProperty.homMk (Over.homMk v ?_), ObjectProperty.hom_ext _
      (Over.OverMorphism.ext hv)⟩
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ.obj.hom) hv)).trans (Over.w f.hom)

/-- A vertex of a cellular map is a cellular map over it. -/
theorem exists_hom_vertex (ψ : CellularOver k) (i : Fin n) (t : Fin ((ψ.obj.left i).len + 1)) :
    ∃ (z : CellularOver k) (_ : z ⟶ ψ),
      ∀ s, (z.obj.hom i).toOrderHom s = (ψ.obj.hom i).toOrderHom t := by
  classical
  let v : MultiSimplex.zero n ⟶ ψ.obj.left := fun j ↦ SimplexCategory.const _ _
    (Function.update (β := fun j ↦ Fin ((ψ.obj.left j).len + 1)) (fun _ ↦ 0) i t j)
  refine ⟨⟨Over.mk (v ≫ ψ.obj.hom), fun _ s ↦ s.elim0⟩,
    ObjectProperty.homMk (Over.homMk v rfl), fun _ ↦ ?_⟩
  show (ψ.obj.hom i).toOrderHom
    (Function.update (β := fun j ↦ Fin ((ψ.obj.left j).len + 1)) (fun _ ↦ 0) i t i) = _
  rw [Function.update_self]

/-- A cell of a cellular map as a cellular map over it. -/
def cellObject (ψ : CellularOver k) (c : Cell ψ.obj.left) : CellularOver k :=
  ⟨Over.mk (cellMap c ≫ ψ.obj.hom), isCellular_comp (fun _ t ↦ by
    obtain rfl : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl) ψ.property⟩

end Canon.MultiSimplex
