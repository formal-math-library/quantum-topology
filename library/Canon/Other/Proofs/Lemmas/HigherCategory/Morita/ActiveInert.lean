import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.BarFinality

/-!
# Active and inert maps of multi-simplices

Every map is an active map onto the span of its values followed by an inert one, universally among
the maps into intervals containing that span. So among the cellular maps into `k` under a map `ψ`
the active ones form a final subcategory.
-/

open CategoryTheory Opposite Simplicial Limits

namespace Canon.MultiSimplex

variable {n : ℕ} {m m' k : MultiSimplex n}

/-- The interval of vertices between the first and the last value of a map. -/
def span (g : m ⟶ k) : MultiSimplex n :=
  fun i ↦ ⦋((g i).toOrderHom (Fin.last _) : ℕ) - (g i).toOrderHom 0⦌

/-- The inclusion of that interval. -/
def spanIncl (g : m ⟶ k) : span g ⟶ k := fun i ↦ SimplexCategory.Hom.mk
  ⟨fun t ↦ ⟨(g i).toOrderHom 0 + t, by
      have := ((g i).toOrderHom (Fin.last _)).isLt
      have : (t : ℕ) < ((g i).toOrderHom (Fin.last _) : ℕ) - (g i).toOrderHom 0 + 1 := t.isLt
      omega⟩,
    fun _ _ h ↦ Fin.mk_le_mk.2 (Nat.add_le_add_left (Fin.le_def.1 h) _)⟩

theorem isInert_spanIncl (g : m ⟶ k) : IsInert (spanIncl g) := fun i t ↦ by
  show ((g i).toOrderHom 0 : ℕ) + ((t : ℕ) + 1) = (g i).toOrderHom 0 + (t : ℕ) + 1
  omega

/-- Inclusions of intervals are monomorphisms. -/
theorem comp_spanIncl_cancel {g : m ⟶ k} {u u' : m' ⟶ span g}
    (h : u ≫ spanIncl g = u' ≫ spanIncl g) : u = u' :=
  funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ Fin.ext
    (Nat.add_left_cancel (congrArg (fun f : m' ⟶ k ↦ ((f i).toOrderHom t : ℕ)) h))))

/-- A map with values in the span of `g` factors through it. -/
theorem exists_comp_spanIncl (g : m ⟶ k) (u : m' ⟶ k)
    (h₀ : ∀ i, (g i).toOrderHom 0 ≤ (u i).toOrderHom 0)
    (h₁ : ∀ i, (u i).toOrderHom (Fin.last _) ≤ (g i).toOrderHom (Fin.last _)) :
    ∃ v : m' ⟶ span g, v ≫ spanIncl g = u := by
  have hb : ∀ i t, ((u i).toOrderHom t : ℕ) - (g i).toOrderHom 0 <
      ((g i).toOrderHom (Fin.last _) : ℕ) - (g i).toOrderHom 0 + 1 := fun i t ↦ by
    have := Fin.le_def.1 ((u i).toOrderHom.monotone (Fin.le_last t))
    have := Fin.le_def.1 (h₁ i)
    omega
  refine ⟨fun i ↦ SimplexCategory.Hom.mk ⟨fun t ↦ ⟨_, hb i t⟩, fun _ _ h ↦ Fin.mk_le_mk.2
    (Nat.sub_le_sub_right (Fin.le_def.1 ((u i).toOrderHom.monotone h)) _)⟩, ?_⟩
  refine funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ Fin.ext ?_))
  show ((g i).toOrderHom 0 : ℕ) + (((u i).toOrderHom t : ℕ) - (g i).toOrderHom 0) = _
  exact Nat.add_sub_cancel'
      (Fin.le_def.1 ((h₀ i).trans ((u i).toOrderHom.monotone (Fin.zero_le t))))

/-- The map onto the span. -/
noncomputable def toSpan (g : m ⟶ k) : m ⟶ span g :=
  (exists_comp_spanIncl g g (fun _ ↦ le_rfl) fun _ ↦ le_rfl).choose

@[simp]
theorem toSpan_comp (g : m ⟶ k) : toSpan g ≫ spanIncl g = g :=
  (exists_comp_spanIncl g g (fun _ ↦ le_rfl) fun _ ↦ le_rfl).choose_spec

theorem isActive_toSpan (g : m ⟶ k) : IsActive (toSpan g) := fun i ↦ by
  have h := fun t ↦ congrArg (fun f : m ⟶ k ↦ ((f i).toOrderHom t : ℕ)) (toSpan_comp g)
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · have e : ((g i).toOrderHom 0 : ℕ) + ((toSpan g i).toOrderHom 0 : ℕ) = _ := h 0
    show ((toSpan g i).toOrderHom 0 : ℕ) = 0
    omega
  · have e : ((g i).toOrderHom 0 : ℕ) + ((toSpan g i).toOrderHom (Fin.last _) : ℕ) = _ :=
      h (Fin.last _)
    show ((toSpan g i).toOrderHom (Fin.last _) : ℕ) =
      ((g i).toOrderHom (Fin.last _) : ℕ) - (g i).toOrderHom 0
    omega

/-- An inert map followed by a cellular one is cellular. -/
theorem isCellular_comp {l : MultiSimplex n} {g : m ⟶ l} {f : l ⟶ k} (hg : IsInert g)
    (hf : IsCellular f) : IsCellular (g ≫ f) := fun i t ↦ by
  have ht := hg i t
  have hlt : ((g i).toOrderHom t.castSucc : ℕ) < (l i).len := by
    have := ((g i).toOrderHom t.succ).isLt
    omega
  have := hf i ⟨_, hlt⟩
  show ((f i).toOrderHom ((g i).toOrderHom t.succ) : ℕ) ≤
    (f i).toOrderHom ((g i).toOrderHom t.castSucc) + 1
  rw [show (g i).toOrderHom t.succ = (⟨_, hlt⟩ : Fin (l i).len).succ from Fin.ext ht]
  exact this

/-- An inert map is cellular. -/
theorem isCellular_of_isInert {g : m ⟶ k} (hg : IsInert g) : IsCellular g :=
  fun i t ↦ (hg i t).le

/-- The only active map out of the unit cell is the map onto the ends. -/
theorem eq_endsMap {g : one n ⟶ k} (hg : IsActive g) : g = endsMap k := by
  rw [← endsMap_comp hg, endsMap_one, Category.id_comp]

/-- Past an active map the ends are those of the composite. -/
theorem IsActive.comp_apply_ends {l : MultiSimplex n} {g : m ⟶ l} (hg : IsActive g) (f : l ⟶ k)
    (i : Fin n) : (f i).toOrderHom 0 = ((g ≫ f) i).toOrderHom 0 ∧
      (f i).toOrderHom (Fin.last _) = ((g ≫ f) i).toOrderHom (Fin.last _) :=
  ⟨(congrArg (f i).toOrderHom (hg i).1).symm, (congrArg (f i).toOrderHom (hg i).2).symm⟩

/-- A map active after an active one is active. -/
theorem IsActive.of_comp {l : MultiSimplex n} {g : m ⟶ l} {f : l ⟶ k} (hg : IsActive g)
    (h : IsActive (g ≫ f)) : IsActive f := fun i ↦
  ⟨(hg.comp_apply_ends f i).1.trans (h i).1, (hg.comp_apply_ends f i).2.trans (h i).2⟩

/-- The active maps among the cellular maps into `k` under `d`. -/
def activeUnder (d : (Over k)ᵒᵖ) :
    ObjectProperty (CostructuredArrow (cellularOver k).ι.op d) :=
  fun X ↦ IsActive X.hom.unop.left

variable {d : (Over k)ᵒᵖ}

/-- The active maps are final among the cellular maps under `d`. -/
theorem isWeakEquivalence_nerve_activeUnder (l : CostructuredArrow (cellularOver k).ι.op d) :
    IsWeakEquivalence
      (terminal.from (nerve (StructuredArrow l (activeUnder d).ι))) := by
  let h : d.unop.left ⟶ l.left.unop.obj.left := l.hom.unop.left
  let x : (cellularOver k).FullSubcategory :=
    ⟨Over.mk (spanIncl h ≫ l.left.unop.obj.hom),
      isCellular_comp (isInert_spanIncl h) l.left.unop.property⟩
  let e : d.unop ⟶ x.obj := Over.homMk (toSpan h)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ l.left.unop.obj.hom) (toSpan_comp h)).trans (Over.w l.hom.unop)))
  let X₀ : (activeUnder d).FullSubcategory :=
    ⟨CostructuredArrow.mk (Y := op x) e.op, isActive_toSpan h⟩
  let r : x ⟶ l.left.unop := ObjectProperty.homMk (Over.homMk (spanIncl h) rfl)
  let S₀ : StructuredArrow l (activeUnder d).ι := StructuredArrow.mk (Y := X₀)
    (CostructuredArrow.homMk r.op (Quiver.Hom.unop_inj (Over.OverMorphism.ext (toSpan_comp h))))
  have hu : ∀ S : StructuredArrow l (activeUnder d).ι, ∃! v : S₀ ⟶ S, True := fun S ↦ by
    let u : S.right.obj.left.unop.obj.left ⟶ l.left.unop.obj.left := S.hom.left.unop.hom.left
    have hS : S.right.obj.hom.unop.left ≫ u = h := congrArg (fun f ↦ f.unop.left)
      (CostructuredArrow.w S.hom)
    have ha : IsActive S.right.obj.hom.unop.left := S.right.property
    have he := fun i ↦ ha.comp_apply_ends u i
    rw [hS] at he
    obtain ⟨v, hv⟩ := exists_comp_spanIncl h u (fun i ↦ (he i).1.ge) fun i ↦ (he i).2.le
    have hv' : v ≫ spanIncl h ≫ l.left.unop.obj.hom = S.right.obj.left.unop.obj.hom := by
      rw [← Category.assoc, hv]
      exact Over.w S.hom.left.unop.hom
    have hev : S.right.obj.hom.unop.left ≫ v = toSpan h :=
      comp_spanIncl_cancel (by rw [Category.assoc, hv, hS, toSpan_comp])
    let q : S.right.obj.left.unop ⟶ x := ObjectProperty.homMk (Over.homMk v hv')
    refine ⟨StructuredArrow.homMk (ObjectProperty.homMk (CostructuredArrow.homMk q.op
      (Quiver.Hom.unop_inj (Over.OverMorphism.ext hev)))) ?_, trivial, fun w _ ↦ ?_⟩
    · exact CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj
        (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hv)))
    · have hw : w.right.hom.left.unop.hom.left ≫ spanIncl h = u :=
        congrArg (fun f ↦ f.left.unop.hom.left) (StructuredArrow.w w)
      exact StructuredArrow.ext _ _ (ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
        (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
          (comp_spanIncl_cancel (hw.trans hv.symm)))))))
  choose v hv hv' using hu
  exact isWeakEquivalence_terminalFrom_nerve_of_natTrans ((Functor.const _).obj S₀) S₀
    { app := fun S ↦ v S
      naturality := fun S S' f ↦ (Category.id_comp (v S')).trans (hv' S' (v S ≫ f) trivial).symm }
    (𝟙 _)

end Canon.MultiSimplex
