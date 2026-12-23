/-
Extension of simplices given on some tuples of vertices.
-/
import Canon.Lemmas.TensorCat.Picard.Nerve.Naming
import Canon.Lemmas.TensorCat.Picard.Nerve.Pentagon

/-!
# Extension of partial simplices of the nerve

Let a simplex be given on some tuples of vertices, all vertices among them. It extends to a
simplex as soon as objects on the other pairs, composites on the other strictly increasing
triples, commutative squares on the other strictly increasing quadruples and pentagons on the
other strictly increasing quintuples are given; the tuples with repeated vertices are filled in.

* `TensorCat.BimodClass.PartialSimplex.exists_unital_frame`: the step for triples.
* `TensorCat.BimodClass.PartialSimplex.exists_preExtends_of_square`: the step for quadruples.
* `TensorCat.BimodClass.PartialSimplex.exists_extends_of_defect`: the step for quintuples.
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory CategoryTheory.Limits MonoidalCategory FinBimodCat

universe w t v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C}
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [IsCategoricalGroup P]
variable {ι : Type} [LinearOrder ι]

omit [LinearOrder ι] in
theorem AssocIso.smul_one {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C} {cP : Composite M₁ M₂ M₁₂}
    {cX : Composite M₁₂ M₃ X} {cQ : Composite M₂ M₃ M₂₃} {cY : Composite M₁ M₂₃ X}
    (a : AssocIso cP cX cQ cY) : a.smul 1 = a := by
  obtain ⟨iso, _, _, _, _, _⟩ := a
  simp only [AssocIso.smul, AssocIso.mk.injEq]
  funext m n x
  ext
  simp

omit [IsCategoricalGroup P] in
theorem GroupPresentation.compositeClass_congr {pres : S.GroupPresentation P}
    {M N L : S.Obj} {c c' : Composite (S.toBimod M) (S.toBimod N) (S.toBimod L)} (h : c = c')
    (hc : S.IsComposite c) (hc' : S.IsComposite c') :
    pres.compositeClass hc = pres.compositeClass hc' := by
  subst h
  rfl

theorem SimplexFrame.unitIso_congr {κ : Type} [LinearOrder κ] {x y : SimplexFrame S κ} (h : x = y)
    (hx : x.IsAllowed) (hy : y.IsAllowed) (pres : S.GroupPresentation P)
    (a : κ) : x.unitIso hx pres a =
      eqToIso (congrArg (fun z : SimplexFrame S κ => pres.name (z.edge a a le_rfl)) h) ≪≫
        y.unitIso hy pres a := by
  subst h
  simp

theorem SimplexFrame.unitIso_pullback {κ : Type} [LinearOrder κ] (x : SimplexFrame S ι)
    (hx : x.IsAllowed) (f : κ →o ι) (pres : S.GroupPresentation P) (a : κ) :
    (x.pullback f).unitIso (fun _ _ => hx _ _) pres a = x.unitIso hx pres (f a) :=
  rfl

namespace PartialSimplex

variable (Q : PartialSimplex S ι)

/-- Every vertex is among the tuples on which the simplex is given. -/
def HasVertices : Prop :=
  ∀ a : ι, Q.Mem (n := 0) ⟨fun _ => a, monotone_const⟩

variable {Q}

theorem mem_of_const (hv : Q.HasVertices) {n : ℕ} (f : Fin (n + 1) →o ι) {a : ι}
    (h : ∀ i, f i = a) : Q.Mem f := by
  have e : (⟨fun _ => a, monotone_const⟩ : Fin 1 →o ι).comp ⟨fun _ => 0, monotone_const⟩ = f :=
    OrderHom.ext _ _ (funext fun i => (h i).symm)
  exact e ▸ Q.mem_comp (n := 0) _ (hv a)

variable (Q) in
/-- A frame that extends a partial simplex has allowed composites where it is given. -/
theorem isComposite_of_mem {x : SimplexFrame S ι} (hx : Q.FrameExtends x) {i j l : ι} (p : i ≤ j)
    (q : j ≤ l) (hm : Q.Mem (tripleMap p q)) : S.IsComposite (x.triangle p q) := by
  have h : (x.pullback (tripleMap p q)).IsAllowed := by
    rw [hx _ hm]
    exact (Q.simplex _ hm).triangle_isComposite
  exact h (i := 0) (j := 1) (l := 2) (by decide) (by decide)

/-- Given composites on the new strictly increasing triples, there is a unital frame. -/
theorem exists_unital_frame (hv : Q.HasVertices)
    (pres : S.GroupPresentation P) (e : ∀ i j : ι, i ≤ j → S.Obj) (he : Q.EdgesExtend e)
    (c₀ : ∀ {i j l : ι} (p : i < j) (q : j < l), ¬ Q.Mem (tripleMap p.le q.le) →
      Composite (S.toBimod (e i j p.le)) (S.toBimod (e j l q.le))
        (S.toBimod (e i l (p.le.trans q.le))))
    (hc₀ : ∀ {i j l : ι} (p : i < j) (q : j < l) (hm : ¬ Q.Mem (tripleMap p.le q.le)),
      S.IsComposite (c₀ p q hm)) :
    ∃ (t : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l),
        Composite (S.toBimod (e i j p)) (S.toBimod (e j l q)) (S.toBimod (e i l (p.trans q))))
      (hx : (SimplexFrame.mk e t).IsAllowed),
      Q.FrameExtends ⟨e, t⟩ ∧ (SimplexFrame.mk e t).IsUnital hx pres ∧
        ∀ {i j l : ι} (p : i < j) (q : j < l) (hm : ¬ Q.Mem (tripleMap p.le q.le)),
          t p.le q.le = c₀ p q hm := by
  classical
  let y : ι → S.Simplex (Fin 1) := fun a => Q.simplex (n := 0) _ (hv a)
  let ε : ∀ a : ι, pres.name (e a a le_rfl) ≅ 𝟙_ P := fun a =>
    eqToIso (congrArg pres.name (he (n := 0) _ (hv a) 0 0 le_rfl).symm) ≪≫
      (y a).toFrame.unitIso (y a).triangle_isComposite pres 0
  have HL : ∀ (a b : ι) (h : a ≤ b), ∃ c : Composite (S.toBimod (e a a le_rfl))
      (S.toBimod (e a b h)) (S.toBimod (e a b h)), ∃ hc : S.IsComposite c,
      pres.compositeClass hc = unitEdgeLeft (ε a) _ :=
    fun a b h => pres.exists_compositeClass_eq _
  have HR : ∀ (a b : ι) (h : a ≤ b), ∃ c : Composite (S.toBimod (e a b h))
      (S.toBimod (e b b le_rfl)) (S.toBimod (e a b h)), ∃ hc : S.IsComposite c,
      pres.compositeClass hc = unitEdgeRight (ε b) _ :=
    fun a b h => pres.exists_compositeClass_eq _
  choose cL hcL hL using HL
  choose cR hcR hR using HR
  let V : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l),
      Composite (S.toBimod (e i j p)) (S.toBimod (e j l q)) (S.toBimod (e i l (p.trans q))) →
        Prop := fun {i j l} p q c =>
    S.IsComposite c ∧ (∀ h : i < j ∧ j < l, ∀ hm, c = c₀ h.1 h.2 hm) ∧
      (∀ h : i = j, HEq c (cL i l (p.trans q))) ∧
        (∀ h : j = l, i ≠ j → HEq c (cR i l (p.trans q)))
  obtain ⟨t, ht, hV⟩ := Q.exists_frameExtends e he V (fun {i j l} p q hm => by
    rcases eq_or_lt_of_le p with rfl | p'
    · exact ⟨cL i l q, hcL _ _ _, fun h => absurd h.1 (lt_irrefl _), fun _ => HEq.rfl,
        fun _ h => absurd rfl h⟩
    rcases eq_or_lt_of_le q with rfl | q'
    · exact ⟨cR i j p, hcR _ _ _, fun h => absurd h.2 (lt_irrefl _),
        fun h => absurd h p'.ne, fun _ _ => HEq.rfl⟩
    · exact ⟨c₀ p' q' hm, hc₀ _ _ _, fun _ _ => rfl, fun h => absurd h p'.ne,
        fun h _ => absurd h q'.ne⟩)
  have hx : (SimplexFrame.mk e t).IsAllowed := fun {i j l} p q =>
    (em (Q.Mem (tripleMap p q))).elim (Q.isComposite_of_mem ht p q) fun hm => (hV p q hm).1
  have hε : ∀ a : ι, (SimplexFrame.mk e t).unitIso hx pres a = ε a := fun a =>
    ((SimplexFrame.mk e t).unitIso_pullback hx ⟨fun _ : Fin 1 => a, monotone_const⟩ pres
      0).symm.trans
        (SimplexFrame.unitIso_congr (ht (n := 0) _ (hv a)) _ (y a).triangle_isComposite pres 0)
  refine ⟨t, hx, ht, fun {a b} h => ⟨?_, ?_⟩,
    fun p q hm => (hV p.le q.le hm).2.1 ⟨p, q⟩ hm⟩
  · by_cases hm : Q.Mem (tripleMap (le_refl a) h)
    · have e₁ : (tripleMap (le_refl a) h).comp
          (quadMap (a := (0 : Fin 3)) (le_refl 0) (le_refl 0) (show (0 : Fin 3) ≤ 2 by decide)) =
            quadMap (le_refl a) le_rfl h :=
        OrderHom.ext _ _ (funext fun s => by fin_cases s <;> rfl)
      exact SimplexFrame.cls_eq_unitEdgeLeft _ hx pres h
        ((SimplexFrame.mk e t).square_of_pullback_eq hx pres (ht _ (e₁ ▸ Q.mem_comp _ hm))
          (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide) (by decide))
    · rw [hε a, ← hL a b h]
      exact GroupPresentation.compositeClass_congr
        (eq_of_heq ((hV _ _ hm).2.2.1 rfl)) _ _
  · by_cases hm : Q.Mem (tripleMap h (le_refl b))
    · have e₁ : (tripleMap h (le_refl b)).comp
          (quadMap (a := (0 : Fin 3)) (show (0 : Fin 3) ≤ 2 by decide) (le_refl 2) (le_refl 2)) =
            quadMap h (le_refl b) le_rfl :=
        OrderHom.ext _ _ (funext fun s => by fin_cases s <;> rfl)
      exact SimplexFrame.cls_eq_unitEdgeRight _ hx pres h
        ((SimplexFrame.mk e t).square_of_pullback_eq hx pres (ht _ (e₁ ▸ Q.mem_comp _ hm))
          (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide) (by decide))
    · have hab : a ≠ b := fun hab => hm (mem_of_const hv _ (a := b) fun i => by
        fin_cases i <;> simp [tripleMap, hab])
      rw [hε b, ← hR a b h]
      exact GroupPresentation.compositeClass_congr
        (eq_of_heq ((hV _ _ hm).2.2.2 rfl hab)) _ _

/-- A unital frame that extends, with commutative new strictly increasing squares, carries
associativity isomorphisms that extend. -/
theorem exists_preExtends_of_square {x : SimplexFrame S ι} (hx : x.IsAllowed)
    {pres : S.GroupPresentation P} (hu : x.IsUnital hx pres) (hf : Q.FrameExtends x)
    (hsq : ∀ {i j l m : ι} (p : i < j) (q : j < l) (r : l < m),
      ¬ Q.Mem (quadMap p.le q.le r.le) → x.Square hx pres p.le q.le r.le) :
    ∃ y : PreSimplex S ι, y.toSimplexFrame = x ∧ Q.PreExtends y := by
  refine Q.exists_preExtends x hf fun {i j l m} p q r hm => ?_
  rw [x.nonempty_tetrahedron_iff hx pres p q r]
  rcases eq_or_lt_of_le p with h | p'
  · exact hu.square p q r (Or.inl h)
  rcases eq_or_lt_of_le q with h | q'
  · exact hu.square p q r (Or.inr (Or.inl h))
  rcases eq_or_lt_of_le r with h | r'
  · exact hu.square p q r (Or.inr (Or.inr h))
  exact hsq p' q' r' hm

variable [IsAlgClosed k] [Simple (𝟙_ C.carrier)]

omit [IsCategoricalGroup P] in
theorem defect_eq_one_of_mem {y : PreSimplex S ι} (hy : Q.PreExtends y)
    {n : ℕ} {f : Fin (n + 1) →o ι} (hm : Q.Mem f) {i j l m o : Fin (n + 1)} (p : i ≤ j)
    (q : j ≤ l) (r : l ≤ m) (s : m ≤ o) : y.defect (f i) (f j) (f l) (f m) (f o) = 1 := by
  rw [← y.defect_pullback f p q r s, hy f hm]
  exact PreSimplex.defect_toPre (Q.simplex f hm) p q r s

omit [IsCategoricalGroup P] [IsAlgClosed k] [Simple (𝟙_ C.carrier)] in
/-- Rescaling away from the given quadruples keeps the data extending. -/
theorem preExtends_rescale {y : PreSimplex S ι} (hy : Q.PreExtends y)
    {β : ι → ι → ι → ι → kˣ}
    (hβ : ∀ {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      Q.Mem (quadMap p q r) → β i j l m = 1) : Q.PreExtends (y.rescale β) := by
  intro n f hf
  rw [← hy f hf]
  refine PreSimplex.ext' rfl fun {i j l m} p q r => heq_of_eq ?_
  have e₁ : f.comp (quadMap p q r) = quadMap (f.monotone p) (f.monotone q) (f.monotone r) :=
    OrderHom.ext _ _ (funext fun s => by fin_cases s <;> rfl)
  change (y.tetrahedron (f.monotone p) (f.monotone q) (f.monotone r)).smul (β _ _ _ _) =
    y.tetrahedron (f.monotone p) (f.monotone q) (f.monotone r)
  rw [hβ _ _ _ (e₁ ▸ Q.mem_comp _ hf)]
  exact AssocIso.smul_one _

omit [IsCategoricalGroup P] in
/-- Data that extend, with allowed composites and no defect on the new strictly increasing
quintuples, give a simplex that extends. -/
theorem exists_extends_of_defect (hv : Q.HasVertices) {y : PreSimplex S ι}
    (hy : Q.PreExtends y) (hc : y.toSimplexFrame.IsAllowed)
    (h : ∀ {i j l m n : ι} (p : i < j) (q : j < l) (r : l < m) (s : m < n),
      ¬ Q.Mem (quintMap p.le q.le r.le s.le) → y.defect i j l m n = 1) :
    ∃ z : S.Simplex ι, Q.Extends z ∧ z.toFrame = y.toSimplexFrame := by
  have hx : ∀ a : ι, y.defect a a a a a = 1 := fun a =>
    defect_eq_one_of_mem (n := 0) (i := 0) (j := 0) (l := 0) (m := 0) (o := 0) hy (hv a)
      le_rfl le_rfl le_rfl le_rfl
  have hn : Q.PreExtends y.normalise := by
    refine preExtends_rescale hy fun {i j l m} p q r hm => ?_
    unfold PreSimplex.normaliser
    have key : ∀ {a b c d o : Fin 4}, a ≤ b → b ≤ c → c ≤ d → d ≤ o →
        y.defect (quadMap p q r a) (quadMap p q r b) (quadMap p q r c) (quadMap p q r d)
          (quadMap p q r o) = 1 := defect_eq_one_of_mem hy hm
    split_ifs
    · exact key (a := 0) (b := 0) (c := 0) (d := 2) (o := 3) (by decide) (by decide) (by decide)
        (by decide)
    · rw [show y.defect i j j j m = 1 from key (a := 0) (b := 1) (c := 1) (d := 1) (o := 3)
        (by decide) (by decide) (by decide) (by decide), inv_one]
    · exact key (a := 0) (b := 1) (c := 2) (d := 2) (o := 2) (by decide) (by decide) (by decide)
        (by decide)
    · rfl
  have hall : ∀ {i j l m n : ι}, i ≤ j → j ≤ l → l ≤ m → m ≤ n →
      y.normalise.defect i j l m n = 1 := by
    intro i j l m n p q r s
    rcases eq_or_lt_of_le p with e₁ | p'
    · exact y.defect_normalise_of_eq hx p q r s (Or.inl e₁)
    rcases eq_or_lt_of_le q with e₂ | q'
    · exact y.defect_normalise_of_eq hx p q r s (Or.inr (Or.inl e₂))
    rcases eq_or_lt_of_le r with e₃ | r'
    · exact y.defect_normalise_of_eq hx p q r s (Or.inr (Or.inr (Or.inl e₃)))
    rcases eq_or_lt_of_le s with e₄ | s'
    · exact y.defect_normalise_of_eq hx p q r s (Or.inr (Or.inr (Or.inr e₄)))
    rw [y.defect_normalise_of_lt p' q' r' s']
    by_cases hm : Q.Mem (quintMap p q r s)
    · exact defect_eq_one_of_mem (i := 0) (j := 1) (l := 2) (m := 3) (o := 4) hy hm
        (by decide) (by decide) (by decide) (by decide)
    · exact h p' q' r' s' hm
  exact ⟨y.normalise.toSimplex (fun p q => hc p q) hall,
    Q.extends_of_preExtends hn, rfl⟩

end PartialSimplex

end TensorCat.BimodClass
