import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeCharts

/-!
# Sheaves on the charts are sheaves on schemes

The functor from the lisse-étale site to the charts of a level is continuous.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

open LisseEtale

namespace Chart

variable {p : Chart S F} {q r : LisseEtale S F} {i : ℕ} {n : ℤ}

variable (p) in
/-- The map from a chart to the scheme of a conjugate. -/
def toScheme (n : ℤ) (h : p.level ≤ i) : p ⟶ (p.scheme n).toChart i :=
  .mk (q := (p.scheme n).toChart i) (AlgHom.id k p.ring) n
    (fun c ↦ congrArg (algebraMap F p.ring) ((frobenius k F ^ n).symm_apply_apply c)) 1
    ((one_smul _ _).trans (mapPoint_id _).symm) h

/-- A map from a chart to a scheme over a quotient stack is linear over `F` on a conjugate. -/
def ofScheme (f : p ⟶ q.toChart i) (h : f.power = n) : p.scheme n ⟶ q :=
  .mk (p := p.scheme n) f.algHom (AlgHom.ext fun c ↦ by
    subst h
    exact (congrArg (fun c ↦ f.algHom (q.structureMap c))
      ((frobenius k F ^ f.power).apply_symm_apply c)).symm.trans
        (f.algHom_frobenius ((frobenius k F ^ f.power).symm c))) f.translation f.translation_smul

theorem toScheme_comp (f : p ⟶ q.toChart i) (h : f.power = n) :
    p.toScheme n f.level_le ≫ chartMap (ofScheme f h) le_rfl = f := by
  obtain ⟨a, ⟨t, ht⟩, m, hm, hl⟩ := f
  let t' : S.Group p.ring := t
  have h₁ : (AlgHom.id k p.ring).comp a = a := rfl
  have h₂ : mapGroup (AlgHom.id k p.ring) t' * 1 = t' := by rw [mapGroup_id, mul_one]
  exact Hom.ext h₁ ((add_zero n).trans h.symm) h₂

theorem ofScheme_comp {q' : LisseEtale S F} {f : p ⟶ q.toChart i} {f' : p ⟶ q'.toChart i}
    {g : q ⟶ r} {g' : q' ⟶ r} (e : f ≫ chartMap g le_rfl = f' ≫ chartMap g' le_rfl)
    (h : f.power = n) (h' : f'.power = n) : ofScheme f h ≫ g = ofScheme f' h' ≫ g' := by
  obtain ⟨a, ⟨t, ht⟩, ha⟩ := g
  obtain ⟨a', ⟨t', ht'⟩, ha'⟩ := g'
  obtain ⟨b, ⟨u, hu⟩, m, hm, hl⟩ := f
  obtain ⟨b', ⟨u', hu'⟩, m', hm', hl'⟩ := f'
  exact LisseEtale.Hom.ext (congrArg Hom.algHom e :) (congrArg Hom.translation e :)

theorem map_toScheme (Q : (Chart S F)ᵒᵖ ⥤ Type*) (f : p ⟶ q.toChart i) (h : f.power = n)
    (x : Q.obj (op (q.toChart i))) : Q.map f.op x =
      Q.map (p.toScheme n f.level_le).op (Q.map (chartMap (ofScheme f h) le_rfl).op x) :=
  (congrArg (fun f ↦ Q.map f.op x) (toScheme_comp f h).symm).trans
    congr($(Q.map_comp (chartMap (ofScheme f h) le_rfl).op (p.toScheme n f.level_le).op) x)

end Chart

instance (i : ℕ) : (charts S F i).IsContinuous (lisseEtaleTopology S F) (etaleTopology S F) :=
  Functor.isContinuous_of_coverPreserving
    { compatible {Q Z T x} hx {Y₁ Y₂ X} f₁ f₂ {g₁ g₂} h₁ h₂ e := by
        have hp : f₂.power = f₁.power :=
          (add_zero f₂.power).symm.trans (congr(($e).power).symm.trans (add_zero f₁.power))
        have h := hx (Chart.ofScheme f₁ rfl) (Chart.ofScheme f₂ hp) h₁ h₂
          (Chart.ofScheme_comp e rfl hp)
        exact (Chart.map_toScheme Q.obj f₁ rfl _).trans
          ((congrArg (Q.obj.map (X.toScheme f₁.power f₁.level_le).op) h).trans
            (Chart.map_toScheme Q.obj f₂ hp _).symm) }
    { cover_preserve {p R} hR P := by
        obtain ⟨q, f, hf, hf', hP⟩ := hR P
        exact ⟨_, (charts S F i).map f, ⟨q, f, 𝟙 _, hf, (Category.id_comp _).symm⟩,
          ⟨rfl, rfl, hf'⟩, hP⟩ }

end WebsterWilliamson.QuotientStack
