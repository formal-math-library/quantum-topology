import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeContinuous

/-!
# Sheaves on schemes are sheaves on the charts

A presheaf on the charts is a sheaf, if it gives a sheaf on the lisse-étale site for every level.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

open LisseEtale

namespace Chart

variable {p : Chart S F} {i : ℕ} {n : ℤ}

theorem isIso_toScheme (n : ℤ) (h : p.level = i) : IsIso (p.toScheme n h.le) := by
  have e₁ : (AlgHom.id k p.ring).comp (AlgHom.id k p.ring) = AlgHom.id k p.ring := rfl
  have e₂ : mapGroup (AlgHom.id k p.ring) (1 : S.Group p.ring) * 1 = 1 :=
    (mul_one _).trans (map_one _)
  have e₃ : (1 : S.Group p.ring) • p.point = mapPoint (AlgHom.id k p.ring) p.point :=
    (one_smul _ _).trans (mapPoint_id _).symm
  let g : (p.scheme n).toChart i ⟶ p := .mk (p := (p.scheme n).toChart i) (AlgHom.id k p.ring) (-n)
    (fun c ↦ by
      have : frobenius k F ^ (-n) = (frobenius k F ^ n).symm := zpow_neg _ _
      exact congrArg (fun σ : F ≃ₐ[k] F ↦ algebraMap F p.ring (σ c)) this) 1 e₃ h.ge
  exact ⟨g, Hom.ext e₁ (add_neg_cancel n) e₂, Hom.ext e₁ (neg_add_cancel n) e₂⟩

instance : IsIso (p.toScheme 0 le_rfl) := isIso_toScheme 0 rfl

/-- A sieve on a chart, as a sieve on its scheme. -/
def schemeSieve (T : Sieve p) : Sieve (p.scheme 0) :=
  (T.pullback (inv (p.toScheme 0 le_rfl))).functorPullback (charts S F p.level)

theorem comp_inv_toScheme {q : Chart S F} (f : q ⟶ p) (h : q.level = p.level) {n : ℤ}
    (hn : (f ≫ p.toScheme 0 le_rfl).power = n) :
    chartMap (ofScheme (f ≫ p.toScheme 0 le_rfl) hn) le_rfl ≫ inv (p.toScheme 0 le_rfl) =
      (have := isIso_toScheme n h; inv (q.toScheme n h.le)) ≫ f := by
  have := isIso_toScheme n h
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact toScheme_comp _ hn

theorem schemeSieve_mem {T : Sieve p} (hT : T ∈ etaleTopology S F p) :
    schemeSieve T ∈ lisseEtaleTopology S F (p.scheme 0) := fun P ↦ by
  obtain ⟨q, f, hf, hf', hP⟩ := hT P
  have hn : (f ≫ p.toScheme 0 le_rfl).power = 0 := (add_zero _).trans hf'.power_eq
  refine ⟨q.scheme 0, ofScheme (f ≫ p.toScheme 0 le_rfl) hn, ?_, hf'.etale, hP⟩
  change T (chartMap _ le_rfl ≫ inv (p.toScheme 0 le_rfl))
  rw [comp_inv_toScheme f hf'.level_eq hn]
  exact T.downward_closed hf _

end Chart

/-- A presheaf on the charts is a sheaf, if it gives sheaves on the lisse-étale site for all
levels. -/
theorem isSheaf_of_charts {Q : (Chart S F)ᵒᵖ ⥤ Type*}
    (hQ : ∀ i, Presieve.IsSheaf (lisseEtaleTopology S F) ((charts S F i).op ⋙ Q)) :
    Presieve.IsSheaf (etaleTopology S F) Q := by
  have map_comp {p q r : Chart S F} (f : p ⟶ q) (g : q ⟶ r) (s : Q.obj (op r)) :
      Q.map f.op (Q.map g.op s) = Q.map (f ≫ g).op s := congr($(Q.map_comp g.op f.op) s).symm
  have inj {p q : Chart S F} (f : p ⟶ q) [IsIso f] {s t : Q.obj (op q)}
      (h : Q.map f.op s = Q.map f.op t) : s = t :=
    (ConcreteCategory.bijective_of_isIso (Q.map f.op)).1 h
  have sep {p : Chart S F} {T : Sieve p} (hT : T ∈ etaleTopology S F p) {s t : Q.obj (op p)}
      (h : ∀ {q : Chart S F} (f : q ⟶ p), T f → Q.map f.op s = Q.map f.op t) : s = t := by
    refine inj (inv (p.toScheme 0 le_rfl)) <|
      (hQ p.level _ (Chart.schemeSieve_mem hT)).isSeparatedFor.ext fun q f hf ↦ ?_
    exact (map_comp (chartMap f le_rfl) _ s).trans ((h _ hf).trans (map_comp _ _ t).symm)
  intro p T hT x hx
  have hx' {q r : Chart S F} (f : q ⟶ p) (hf : T f) (g : r ⟶ q) {f' : r ⟶ p} (h : g ≫ f = f')
      (hf' : T f') : Q.map g.op (x f hf) = x f' hf' := by
    subst h
    exact (hx.to_sieveCompatible f g hf).symm
  let e := p.toScheme 0 le_rfl
  obtain ⟨t, ht, -⟩ := hQ p.level _ (Chart.schemeSieve_mem hT)
    (fun q f hf ↦ x (chartMap f le_rfl ≫ inv e) hf) fun q₁ q₂ r g₁ g₂ f₁ f₂ h₁ h₂ h ↦ by
      have h' := (chartMap_comp g₁ f₁ le_rfl le_rfl).trans
        ((congrArg (chartMap · (le_refl p.level)) h).trans (chartMap_comp g₂ f₂ le_rfl le_rfl).symm)
      exact hx (chartMap g₁ le_rfl) (chartMap g₂ le_rfl) h₁ h₂ ((Category.assoc ..).symm.trans
        ((congrArg (· ≫ inv e) h').trans (Category.assoc ..)))
  have h₁ {q : Chart S F} (f : q ⟶ p) (hf : T f) (hq : q.level = p.level) :
      Q.map f.op (Q.map e.op t) = x f hf := by
    have hn : (f ≫ e).power = (f ≫ e).power := rfl
    have := Chart.isIso_toScheme (f ≫ e).power hq
    have hg : T (chartMap (Chart.ofScheme (f ≫ e) hn) le_rfl ≫ inv e) := by
      rw [Chart.comp_inv_toScheme f hq hn]
      exact T.downward_closed hf _
    have h : q.toScheme (f ≫ e).power hq.le ≫ chartMap (Chart.ofScheme (f ≫ e) hn) le_rfl ≫ inv e =
        f := by
      rw [Chart.comp_inv_toScheme f hq hn, IsIso.hom_inv_id_assoc]
    refine (map_comp f e t).trans ((Chart.map_toScheme Q (f ≫ e) hn t).trans ?_)
    exact (congrArg (Q.map (q.toScheme (f ≫ e).power hq.le).op) (ht _ hg)).trans (hx' _ hg _ h hf)
  have key {q : Chart S F} (f : q ⟶ p) (hf : T f) : Q.map f.op (Q.map e.op t) = x f hf := by
    let U : Sieve q :=
      { arrows s g := ∃ (r : Chart S F) (h : r ⟶ p) (f' : s ⟶ r), T h ∧ r.level = p.level ∧
          g ≫ f = f' ≫ h
        downward_closed := fun {s s' g} ⟨r, h, f', hh, hr, e⟩ g' ↦
          ⟨r, h, g' ≫ f', hh, hr, by rw [Category.assoc, e, Category.assoc]⟩ }
    refine sep (T := U) (fun P ↦ ?_) fun g ⟨r, h, f', hh, hr, e'⟩ ↦ ?_
    · obtain ⟨r, h, hh, hh', P', hP'⟩ := hT (P.comap f.algHom.toRingHom)
      obtain ⟨s, h', f', T', hs, e', hT', -⟩ := hh'.exists_pullback P P' hP'.symm
      exact ⟨s, h', ⟨r, h, f', hh, hh'.level_eq, e'⟩, hs, T', hT'⟩
    · rw [map_comp, hx' f hf g rfl (T.downward_closed hf g), ← hx' h hh f' e'.symm, ← h₁ h hh hr,
        map_comp f' h, e']
  exact ⟨Q.map e.op t, fun q f hf ↦ key f hf, fun t' ht' ↦ sep hT fun f hf ↦
    (ht' f hf).trans (key f hf).symm⟩

end WebsterWilliamson.QuotientStack
