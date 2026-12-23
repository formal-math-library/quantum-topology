/-
Planar webs modulo more relations.
-/
import Canon.Lemmas.WebCategory.DiagEq

/-!
# Webs modulo more relations

* `Skein.PlanarWebCategory.moreRelations`: the functor from webs modulo some relations to webs
  modulo more of them.  It is full, linear and monoidal.
* `Skein.PlanarWebCategory.map_eq_of_moreRelations`: a linear monoidal functor that satisfies the
  further relations identifies what they identify.
-/

universe u

open CategoryTheory MonoidalCategory PresentedBicategory

namespace Skein.PlanarWebCategory

open PlanarWebSignature

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} {rel rel' : S.Relations K}

/-- What vanishes modulo some relations vanishes modulo more of them. -/
theorem relSpan_mono (h : rel ≤ rel') (s t : List S.Colour) :
    relSpan rel s t ≤ relSpan rel' s t := by
  refine Submodule.span_mono ?_
  rintro _ ⟨l, r, x, y, ρ, α, β, hR, hρ, hα, hβ, rfl⟩
  exact ⟨l, r, x, y, ρ, α, β, hR.imp_left (Or.imp_right fun e => h x y e), hρ, hα, hβ, rfl⟩

/-- An equation modulo some relations holds modulo more of them. -/
theorem DiagEq.mono (h : rel ≤ rel') {s t : List S.Colour} {m n : S.Diagram K}
    (e : DiagEq rel s t m n) : DiagEq rel' s t m n :=
  ⟨e.mem_left, e.mem_right, relSpan_mono h s t e.sub_mem⟩

/-- Webs modulo some relations as webs modulo more of them. -/
def moreRelations (h : rel ≤ rel') : PlanarWebCategory S rel ⥤ PlanarWebCategory S rel' where
  obj s := ⟨s.word⟩
  map {s t} f := Quotient.liftOn' f (fun m => Hom₂.mk (allRelations rel') m.1 m.2) fun m n e =>
    Hom₂.mk_eq_mk_iff.2 <| by
      have e' := (Submodule.quotientRel_def _).1 e
      exact relSpan_mono h s.word t.word e'
  map_id _ := rfl
  map_comp {s t u} f g := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
    rfl

variable (h : rel ≤ rel')

instance : (moreRelations h).Full where
  map_surjective f := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    exact ⟨homMk m hm, rfl⟩

instance : (moreRelations h).Additive where
  map_add {s t f g} := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
    rfl

instance : (moreRelations h).Linear K where
  map_smul {s t} f r := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    rfl

/-- The monoidal structure: words are not changed. -/
def moreRelationsCoreMonoidal : (moreRelations h).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := Iso.refl _
  μIso_hom_natural_left {X Y} f Z := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    exact Hom₂.mk_congr ((mul_one _).trans (one_mul _).symm)
  μIso_hom_natural_right {Y Y'} X f := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    exact Hom₂.mk_congr ((mul_one _).trans (one_mul _).symm)
  associativity X Y Z := by
    refine (congrArg (fun f => _ ≫ _ ≫ (moreRelations h).map f)
      (eqToHom_eq_homMk (congrArg mk (List.append_assoc X.word Y.word Z.word)))).trans
        (Eq.trans ?_ (congrArg (· ≫ _ ≫ _)
          (eqToHom_eq_homMk (congrArg mk (List.append_assoc X.word Y.word Z.word)))).symm)
    exact Hom₂.mk_congr (by simp)
  left_unitality X := by
    refine (eqToHom_eq_homMk (congrArg mk (List.nil_append X.word))).trans
      (Eq.trans ?_ (congrArg (fun f => _ ≫ _ ≫ (moreRelations h).map f)
        (eqToHom_eq_homMk (congrArg mk (List.nil_append X.word)))).symm)
    exact Hom₂.mk_congr (by simp)
  right_unitality X := by
    refine (eqToHom_eq_homMk (congrArg mk (List.append_nil X.word))).trans
      (Eq.trans ?_ (congrArg (fun f => _ ≫ _ ≫ (moreRelations h).map f)
        (eqToHom_eq_homMk (congrArg mk (List.append_nil X.word)))).symm)
    exact Hom₂.mk_congr (by simp)

instance : (moreRelations h).Monoidal :=
  (moreRelationsCoreMonoidal h).toMonoidal

/-- A combination with a factor between vertical strands. -/
theorem homMk_mul_whisk_mul {s t : PlanarWebCategory S rel} {l r x y : List S.Colour}
    {ρ α β : S.Diagram K} (hρ : ρ ∈ webSpan K x y) (hα : α ∈ webSpan K s.word (l ++ x ++ r))
    (hβ : β ∈ webSpan K (l ++ y ++ r) t.word)
    (h : α * whisk K l r ρ * β ∈ webSpan K s.word t.word) :
    (homMk (α * whisk K l r ρ * β) h : s ⟶ t) =
      ((homMk α hα : s ⟶ ((⟨l⟩ : PlanarWebCategory S rel) ⊗ ⟨x⟩) ⊗ ⟨r⟩) ≫
        (_ ◁ (homMk ρ hρ : (⟨x⟩ : PlanarWebCategory S rel) ⟶ ⟨y⟩)) ▷ _) ≫
        (homMk β hβ : ((⟨l⟩ : PlanarWebCategory S rel) ⊗ ⟨y⟩) ⊗ ⟨r⟩ ⟶ t) := by
  refine Hom₂.mk_congr ?_
  simp [whisk_whisk]

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [Linear K C] (F : PlanarWebCategory S rel ⥤ C) [F.Monoidal] [F.Additive] [F.Linear K]

omit [Linear K C] [F.Additive] [F.Linear K] in
/-- A combination with a factor that goes to zero goes to zero. -/
theorem map_homMk_mul_whisk_mul {s t : PlanarWebCategory S rel} {l r x y : List S.Colour}
    {ρ α β : S.Diagram K} (hρ : ρ ∈ webSpan K x y) (hα : α ∈ webSpan K s.word (l ++ x ++ r))
    (hβ : β ∈ webSpan K (l ++ y ++ r) t.word) (h : α * whisk K l r ρ * β ∈ webSpan K s.word t.word)
    (hF : F.map (homMk ρ hρ : (⟨x⟩ : PlanarWebCategory S rel) ⟶ ⟨y⟩) = 0) :
    F.map (homMk (α * whisk K l r ρ * β) h : s ⟶ t) = 0 := by
  rw [homMk_mul_whisk_mul hρ hα hβ h, F.map_comp, F.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft, hF]
  simp

/-- A linear monoidal functor that satisfies relations kills what vanishes modulo them. -/
theorem map_homMk_eq_zero
    (hF : ∀ (x y : List S.Colour) (m : S.Diagram K) (hm : m ∈ webSpan K x y), m ∈ rel' x y →
      F.map (homMk m hm : (⟨x⟩ : PlanarWebCategory S rel) ⟶ ⟨y⟩) = 0)
    {s t : PlanarWebCategory S rel} {m : S.Diagram K} (hm : m ∈ webSpan K s.word t.word)
    (h : m ∈ relSpan rel' s.word t.word) : F.map (homMk m hm : s ⟶ t) = 0 := by
  have zero : ∀ {x y : PlanarWebCategory S rel} {m : S.Diagram K}
      (hm : m ∈ webSpan K x.word y.word),
      m ∈ relSpan rel x.word y.word → F.map (homMk m hm : x ⟶ y) = 0 :=
    fun hm h => (congrArg F.map (Hom₂.mk_eq_zero_iff.2 h)).trans (F.map_zero _ _)
  induction h using Submodule.span_induction with
  | mem m h =>
    obtain ⟨l, r, x, y, ρ, α, β, hR, hρ, hα, hβ, rfl⟩ := h
    refine map_homMk_mul_whisk_mul F hρ hα hβ hm ?_
    rcases hR with (hR | hR) | hR
    · exact zero (x := ⟨x⟩) (y := ⟨y⟩) hρ (mem_ideal_of_mem (.inl hR) hρ)
    · exact hF x y ρ hρ hR
    · exact zero (x := ⟨x⟩) (y := ⟨y⟩) hρ (mem_ideal_of_mem_exch (a := ()) hR)
  | zero => exact zero _ (zero_mem _)
  | add m n hm' hn' ihm ihn =>
    have hm' : m ∈ webSpan K s.word t.word := ideal_le_cells _ _ _ hm'
    have hn' : n ∈ webSpan K s.word t.word := ideal_le_cells _ _ _ hn'
    refine (congrArg F.map (Hom₂.mk_add hm' hn')).trans (F.map_add.trans ?_)
    exact (congrArg₂ (· + ·) (ihm hm') (ihn hn')).trans (add_zero _)
  | smul c m hm' ih =>
    have hm' : m ∈ webSpan K s.word t.word := ideal_le_cells _ _ _ hm'
    exact (congrArg F.map (Hom₂.mk_smul c hm')).trans
      ((F.map_smul _ _).trans ((congrArg (c • ·) (ih hm')).trans (smul_zero _)))

/-- A linear monoidal functor that satisfies more relations identifies what they identify. -/
theorem map_eq_of_moreRelations (h : rel ≤ rel')
    (hF : ∀ (x y : List S.Colour) (m : S.Diagram K) (hm : m ∈ webSpan K x y), m ∈ rel' x y →
      F.map (homMk m hm : (⟨x⟩ : PlanarWebCategory S rel) ⟶ ⟨y⟩) = 0)
    {s t : PlanarWebCategory S rel} {f g : s ⟶ t}
    (e : (moreRelations h).map f = (moreRelations h).map g) : F.map f = F.map g := by
  rw [← sub_eq_zero, ← F.map_sub]
  rw [← sub_eq_zero, ← Functor.map_sub] at e
  obtain ⟨m, hm, hf⟩ := Hom₂.exists_mk (f - g)
  rw [hf] at e ⊢
  exact map_homMk_eq_zero F hF hm (Hom₂.mk_eq_zero_iff.1 e)

/-- The functor on webs modulo more relations given by a linear monoidal functor that satisfies
them. -/
def descend (hF : ∀ (x y : List S.Colour) (m : S.Diagram K) (hm : m ∈ webSpan K x y),
      m ∈ rel' x y → F.map (homMk m hm : (⟨x⟩ : PlanarWebCategory S rel) ⟶ ⟨y⟩) = 0) :
    PlanarWebCategory S rel' ⥤ C where
  obj s := F.obj ⟨s.word⟩
  map {s t} f := Quotient.liftOn' f
    (fun m => F.map (homMk m.1 m.2 : (⟨s.word⟩ : PlanarWebCategory S rel) ⟶ ⟨t.word⟩))
    fun m n e => by
      have e' := (Submodule.quotientRel_def _).1 e
      have h := map_homMk_eq_zero F hF (s := ⟨s.word⟩) (t := ⟨t.word⟩) (sub_mem m.2 n.2) e'
      rw [← sub_eq_zero, ← F.map_sub]
      exact h
  map_id s := F.map_id _
  map_comp {s t u} f g := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
    exact F.map_comp (homMk m hm : (⟨s.word⟩ : PlanarWebCategory S rel) ⟶ ⟨t.word⟩)
      (homMk n hn : (⟨t.word⟩ : PlanarWebCategory S rel) ⟶ ⟨u.word⟩)

/-- The functor is the given one on webs modulo fewer relations. -/
theorem moreRelations_comp_descend (h : rel ≤ rel')
    (hF : ∀ (x y : List S.Colour) (m : S.Diagram K) (hm : m ∈ webSpan K x y), m ∈ rel' x y →
      F.map (homMk m hm : (⟨x⟩ : PlanarWebCategory S rel) ⟶ ⟨y⟩) = 0) :
    moreRelations h ⋙ descend F hF = F :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq <| by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    rfl

end Skein.PlanarWebCategory
