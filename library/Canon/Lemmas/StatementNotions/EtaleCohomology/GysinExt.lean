import Canon.Lemmas.StatementNotions.EtaleCohomology.DirectImageExt

/-!
# The Gysin sequence on extensions

Let `L ⊣ F` be inverse and direct image, and let `M` have no direct images after the first one, as
the roots of unity on a torsor under the multiplicative group. The long exact sequence compares the
extensions of `M` by `L T` with those of `F M` and of the first direct image by `T`. Its connecting
map is the product with the class of a sequence of four terms.

## Main definitions

* `EtaleCohomology.TwoExtension`: exact sequences of four terms and their classes.
* `EtaleCohomology.IsGysin`: the long exact sequence.

## Main results

* `EtaleCohomology.isGysin`: a local criterion for a sequence of four terms.
-/

universe w w' v v' u u'

open CategoryTheory Limits Abelian

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An exact sequence `0 ⟶ K ⟶ A ⟶ B ⟶ R ⟶ 0`, split into two short exact sequences. -/
structure TwoExtension (R K : C) where
  /-- The second term. -/
  A : C
  /-- The image of the map in the middle. -/
  Q : C
  /-- The third term. -/
  B : C
  /-- The first map. -/
  i : K ⟶ A
  /-- The map to the image. -/
  p : A ⟶ Q
  /-- The inclusion of the image. -/
  j : Q ⟶ B
  /-- The last map. -/
  q : B ⟶ R
  i_p : i ≫ p = 0
  j_q : j ≫ q = 0
  shortExact_left : (ShortComplex.mk i p i_p).ShortExact
  shortExact_right : (ShortComplex.mk j q j_q).ShortExact

namespace TwoExtension

variable {R K R' K' : C} (E : TwoExtension R K) (E' : TwoExtension R' K')

/-- An exact sequence of four terms. -/
def ofExact₂ {A B : C} {f : K ⟶ A} {g : A ⟶ B} {h : B ⟶ R} {z : f ≫ g = 0} {z' : g ≫ h = 0}
    (hf : (ShortComplex.mk f g z).Exact) (hg : (ShortComplex.mk g h z').Exact) [Mono f] [Epi h] :
    TwoExtension R K :=
  have hz : f ≫ kernel.lift h g z' = 0 := by
    rw [← cancel_mono (kernel.ι h), Category.assoc, kernel.lift_ι, z, zero_comp]
  { A := A
    Q := kernel h
    B := B
    i := f
    p := kernel.lift h g z'
    j := kernel.ι h
    q := h
    i_p := hz
    j_q := kernel.condition _
    shortExact_left :=
      { exact := by
          let φ : ShortComplex.mk f (kernel.lift h g z') hz ⟶ ShortComplex.mk f g z :=
            ⟨𝟙 _, 𝟙 _, kernel.ι h, by simp, by simp⟩
          have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
          have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
          have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι h))
          exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hf
        mono_f := ‹Mono f›
        epi_g := (ShortComplex.exact_iff_epi_kernel_lift _).1 hg }
    shortExact_right :=
      { exact := ShortComplex.exact_kernel h
        mono_f := (inferInstance : Mono (kernel.ι _))
        epi_g := ‹Epi h› } }

/-- A left exact sequence and the cokernel of its second map. -/
def ofExact {A B : C} {f : K ⟶ A} {g : A ⟶ B} {z : f ≫ g = 0} (h : (ShortComplex.mk f g z).Exact)
    [Mono f] : TwoExtension (cokernel g) K :=
  .ofExact₂ h (ShortComplex.exact_cokernel g)

variable {E E'} in
/-- The map of the images in the middle. -/
theorem exists_map {k : K ⟶ K'} {a : E.A ⟶ E'.A} {b : E.B ⟶ E'.B} (hka : E.i ≫ a = k ≫ E'.i)
    (hab : E.p ≫ E.j ≫ b = a ≫ E'.p ≫ E'.j) :
    ∃ φ : E.Q ⟶ E'.Q, a ≫ E'.p = E.p ≫ φ ∧ φ ≫ E'.j = E.j ≫ b := by
  have := E.shortExact_left.epi_g
  let φ : E.Q ⟶ E'.Q := E.shortExact_left.exact.desc (a ≫ E'.p) (by
    dsimp
    rw [← Category.assoc, hka, Category.assoc, E'.i_p, comp_zero])
  have hφ : E.p ≫ φ = a ≫ E'.p := E.shortExact_left.exact.g_desc _ _
  refine ⟨φ, hφ.symm, ?_⟩
  have : Epi E.p := E.shortExact_left.epi_g
  rw [← cancel_epi E.p, ← Category.assoc, hφ, Category.assoc, hab]

variable [HasExt.{w} C]

/-- The class of a sequence of four terms. -/
def extClass : Ext R K 2 :=
  E.shortExact_right.extClass.comp E.shortExact_left.extClass rfl

variable {E E'} in
/-- The classes of two sequences of four terms with a map between them. -/
theorem extClass_comp {k : K ⟶ K'} {a : E.A ⟶ E'.A} {b : E.B ⟶ E'.B} {r : R ⟶ R'}
    (hka : E.i ≫ a = k ≫ E'.i) (hab : E.p ≫ E.j ≫ b = a ≫ E'.p ≫ E'.j)
    (hbr : E.q ≫ r = b ≫ E'.q) :
    E.extClass.comp (Ext.mk₀ k) (add_zero 2) = (Ext.mk₀ r).comp E'.extClass (zero_add 2) := by
  obtain ⟨φ, hφ, hφj⟩ := exists_map hka hab
  have hl := ShortComplex.ShortExact.extClass_naturality E.shortExact_left E'.shortExact_left
    ⟨k, a, φ, hka.symm, hφ⟩
  have hr := ShortComplex.ShortExact.extClass_naturality E.shortExact_right E'.shortExact_right
    ⟨φ, b, r, hφj, hbr.symm⟩
  dsimp at hl hr
  rw [extClass, extClass, Ext.comp_assoc_of_third_deg_zero, hl,
    ← Ext.comp_assoc_of_second_deg_zero, hr]
  exact Ext.comp_assoc _ _ _ _ _ (by lia)

end TwoExtension

variable {D : Type u'} [Category.{v'} D] [Abelian D] {L : C ⥤ D} {F : D ⥤ C} [HasExt.{w'} D]
  [HasExt.{w} C] {G : ObjectProperty C} (adj : L ⊣ F) [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

section Injective

variable {S : ShortComplex D} (hS : S.ShortExact) {Q R : C} {p : F.obj S.X₂ ⟶ Q}
  {j : Q ⟶ F.obj S.X₃} {q : F.obj S.X₃ ⟶ R} (hpj : p ≫ j = F.map S.g) {h₁ : F.map S.f ≫ p = 0}
  {h₂ : j ≫ q = 0} (hl : (ShortComplex.mk _ _ h₁).ShortExact)
  (hr : (ShortComplex.mk _ _ h₂).ShortExact)

include hpj in
theorem pullExt_comp_left (T : C) {n m : ℕ} (hn : n + 1 = m) (w : Ext T Q n) :
    pullExt adj T S.X₁ m (w.comp hl.extClass hn) =
      (pullExt adj T S.X₃ n (w.comp (Ext.mk₀ j) (add_zero n))).comp hS.extClass hn := by
  have := pullExt_comp_extClass adj hS hl (a := 𝟙 _) (b := 𝟙 _) (c := j) (by simp)
    (by simpa using hpj) T hn w
  simpa using this

variable [EnoughInjectives D] (hG : G.IsSeparating) [Injective S.X₂] [Injective (F.obj S.X₂)]
  (h : IsPushAcyclic L G 0 S.X₃)

include hG hS h hpj in
theorem pullExt_eq_zero_iff_of_injective (T : C) (n : ℕ) (x : Ext T (F.obj S.X₁) (n + 2)) :
    pullExt adj T S.X₁ (n + 2) x = 0 ↔
      ∃ r : Ext T R n, (r.comp hr.extClass rfl).comp hl.extClass rfl = x := by
  constructor
  · intro hx
    obtain ⟨w, rfl⟩ := Ext.covariant_sequence_exact₁ _ hl x (Ext.eq_zero_of_injective _)
      (n₀ := n + 1) rfl
    rw [pullExt_comp_left adj hS hpj hl] at hx
    obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ _ hS _ _ hx
    rw [v.eq_zero_of_injective, Ext.zero_comp, eq_comm,
      map_eq_zero_iff _ (bijective_pullExt hG h T (n + 1)).1] at hv
    obtain ⟨r, rfl⟩ := Ext.covariant_sequence_exact₁ _ hr w hv (n₀ := n) rfl
    exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    have hz : hr.extClass.comp (Ext.mk₀ j) (add_zero 1) = 0 := hr.extClass_comp
    rw [pullExt_comp_left adj hS hpj hl, Ext.comp_assoc_of_third_deg_zero, hz, Ext.comp_zero,
      map_zero, Ext.zero_comp]

omit [Injective (F.obj S.X₂)] in
include hG h hpj in
theorem exists_eq_of_pullExt_comp_eq (T : C) {n : ℕ} {w : Ext T Q n} {z : Ext T (F.obj S.X₃) n}
    (hw : (pullExt adj T S.X₃ n (w.comp (Ext.mk₀ j) (add_zero n))).comp hS.extClass rfl =
      (pullExt adj T S.X₃ n z).comp hS.extClass rfl) :
    ∃ w' : Ext T (F.obj S.X₂) n,
      z = (w + w'.comp (Ext.mk₀ p) (add_zero n)).comp (Ext.mk₀ j) (add_zero n) := by
  obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ _ hS
    (pullExt adj T S.X₃ n (z - w.comp (Ext.mk₀ j) (add_zero n))) rfl (by
      rw [sub_eq_add_neg, map_add, map_neg, Ext.add_comp, Ext.neg_comp, hw, add_neg_cancel])
  obtain ⟨v', rfl⟩ := (bijective_pullExt (adj := adj) hG (.of_injective S.X₂) T n).2 v
  rw [← pullExt_comp_mk₀, (bijective_pullExt hG h T n).1.eq_iff, ← hpj, eq_sub_iff_add_eq'] at hv
  refine ⟨v', ?_⟩
  rw [← hv, Ext.add_comp, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

include hG hS h hpj in
theorem surjective_pullExt_iff_of_injective (T : C) (n : ℕ) :
    Function.Surjective (pullExt adj T S.X₁ (n + 1)) ↔
      ∀ r : Ext T R n, (r.comp hr.extClass rfl).comp hl.extClass rfl = 0 → r = 0 := by
  constructor
  · intro hs r hrz
    obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ _ hl _ _ hrz
    rw [v.eq_zero_of_injective, Ext.zero_comp] at hv
    obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₃ _ hr _ _ hv.symm
    obtain ⟨x, hx⟩ := hs ((pullExt adj T S.X₃ n z).comp hS.extClass rfl)
    obtain ⟨w, rfl⟩ := Ext.covariant_sequence_exact₁ _ hl x (Ext.eq_zero_of_injective _)
      (n₀ := n) rfl
    rw [pullExt_comp_left adj hS hpj hl] at hx
    obtain ⟨w', rfl⟩ := exists_eq_of_pullExt_comp_eq adj hS hpj hG h T hx
    have hz : (Ext.mk₀ j).comp (Ext.mk₀ q) (add_zero 0) = 0 := by
      rw [Ext.mk₀_comp_mk₀, h₂, Ext.mk₀_zero]
    exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans
      ((congrArg (Ext.comp _ · _) hz).trans (Ext.comp_zero _ _ _ _ _))
  · intro hi y
    obtain ⟨u, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS y (Ext.eq_zero_of_injective _)
      (n₀ := n) rfl
    obtain ⟨z, rfl⟩ := (bijective_pullExt (adj := adj) hG h T n).2 u
    have hz : (Ext.mk₀ q).comp hr.extClass (zero_add 1) = 0 := hr.comp_extClass
    have := hi (z.comp (Ext.mk₀ q) (add_zero n)) (by
      rw [Ext.comp_assoc_of_second_deg_zero, hz, Ext.comp_zero, Ext.zero_comp])
    obtain ⟨w, rfl⟩ := Ext.covariant_sequence_exact₂ _ hr _ this
    exact ⟨_, pullExt_comp_left adj hS hpj hl T rfl w⟩

include hG hS h hpj hl hr in
theorem injective_pullExt_one_of_injective (T : C) : Function.Injective (pullExt adj T S.X₁ 1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨w, rfl⟩ := Ext.covariant_sequence_exact₁ _ hl x (Ext.eq_zero_of_injective _)
    (n₀ := 0) rfl
  rw [pullExt_comp_left adj hS hpj hl] at hx
  obtain ⟨w', hw⟩ := exists_eq_of_pullExt_comp_eq adj hS hpj hG h T (w := w) (z := 0)
    (by rw [map_zero, Ext.zero_comp, hx])
  obtain ⟨f, hf⟩ := (Ext.mk₀_bijective _ _).2 (w + w'.comp (Ext.mk₀ p) (add_zero 0))
  have := hr.mono_f
  have hf₀ : f = 0 := by
    rw [← hf, Ext.mk₀_comp_mk₀, eq_comm, Ext.mk₀_eq_zero_iff] at hw
    exact (cancel_mono j).1 (hw.trans zero_comp.symm)
  rw [hf₀, Ext.mk₀_zero, eq_comm, add_eq_zero_iff_eq_neg] at hf
  have hz : (Ext.mk₀ p).comp hl.extClass (zero_add 1) = 0 := hl.comp_extClass
  rw [hf, Ext.neg_comp, Ext.comp_assoc_of_second_deg_zero, hz, Ext.comp_zero, neg_zero]

end Injective

variable {M : D} {R K : C}

/-- The Gysin sequence of `M`, with the class of a sequence of four terms as connecting map. -/
structure IsGysin (M : D) (E : TwoExtension R K) (k : K ⟶ F.obj M) : Prop where
  injective_pullExt (T : C) : Function.Injective (pullExt adj T M 1)
  pullExt_eq_zero_iff (T : C) (n : ℕ) (x : Ext T K (n + 2)) :
    pullExt adj T M (n + 2) (x.comp (Ext.mk₀ k) (add_zero _)) = 0 ↔
      ∃ r : Ext T R n, r.comp E.extClass rfl = x
  surjective_pullExt_iff (T : C) (n : ℕ) :
    Function.Surjective (pullExt adj T M (n + 1)) ↔
      ∀ r : Ext T R n, r.comp E.extClass rfl = 0 → r = 0

variable {adj}

omit [Abelian D] [HasExt.{w'} D] in
theorem bijective_comp_mk₀ (T : C) (n : ℕ) {A B : C} (f : A ⟶ B) [IsIso f] :
    Function.Bijective fun s : Ext T A n => s.comp (Ext.mk₀ f) (add_zero n) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun s => s.comp (Ext.mk₀ (inv f)) (add_zero n), fun s => ?_, fun s => ?_⟩
  all_goals dsimp only; rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]; simp

theorem IsGysin.of_iso {R' K' : C} {E : TwoExtension R K} {k : K ⟶ F.obj M} (h : IsGysin adj M E k)
    {E' : TwoExtension R' K'} (e : K' ⟶ K) (r : R' ⟶ R) [IsIso e] [IsIso r]
    (he : E'.extClass.comp (Ext.mk₀ e) (add_zero 2) = (Ext.mk₀ r).comp E.extClass (zero_add 2)) :
    IsGysin adj M E' (e ≫ k) := by
  have hE : ∀ {T : C} {n : ℕ} (s : Ext T R' n),
      (s.comp (Ext.mk₀ r) (add_zero n)).comp E.extClass rfl =
        (s.comp E'.extClass rfl).comp (Ext.mk₀ e) (add_zero _) := fun s => by
    rw [Ext.comp_assoc_of_third_deg_zero, he, Ext.comp_assoc_of_second_deg_zero]
  exact
    { injective_pullExt := h.injective_pullExt
      pullExt_eq_zero_iff T n x := by
        rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, h.pullExt_eq_zero_iff,
          (bijective_comp_mk₀ T n r).2.exists]
        exact exists_congr fun s => by rw [hE, (bijective_comp_mk₀ T _ e).1.eq_iff]
      surjective_pullExt_iff T n := by
        rw [h.surjective_pullExt_iff, (bijective_comp_mk₀ T n r).2.forall]
        exact forall_congr' fun s => by
          rw [hE]
          exact imp_congr ((bijective_comp_mk₀ T _ e).1.eq_iff' (Ext.zero_comp ..))
            ((bijective_comp_mk₀ T n r).1.eq_iff' (Ext.zero_comp ..)) }

theorem isGysin_of_injective [EnoughInjectives D] (hG : G.IsSeparating) {S : ShortComplex D}
    (hS : S.ShortExact) [Injective S.X₂] (h : IsPushAcyclic L G 1 S.X₁)
    {z : F.map S.f ≫ F.map S.g = 0} (hF : (ShortComplex.mk _ _ z).Exact) [Mono (F.map S.f)] :
    IsGysin adj S.X₁ (.ofExact hF) (𝟙 _) := by
  have : Injective (F.obj S.X₂) := Injective.injective_of_adjoint adj _
  have h' : IsPushAcyclic L G 0 S.X₃ := h.of_shortExact hS le_rfl
  let E := TwoExtension.ofExact hF
  have hpj : E.p ≫ E.j = F.map S.g := Abelian.image.fac _
  exact
    { injective_pullExt T :=
        injective_pullExt_one_of_injective adj hS hpj E.shortExact_left E.shortExact_right hG h' T
      pullExt_eq_zero_iff T n x := by
        rw [Ext.comp_mk₀_id, pullExt_eq_zero_iff_of_injective adj hS hpj E.shortExact_left
          E.shortExact_right hG h']
        exact exists_congr fun r => Eq.congr_left (Ext.comp_assoc _ _ _ _ _ rfl)
      surjective_pullExt_iff T n := by
        rw [surjective_pullExt_iff_of_injective adj hS hpj E.shortExact_left E.shortExact_right
          hG h']
        exact forall_congr' fun r => imp_congr_left (Eq.congr_left (Ext.comp_assoc _ _ _ _ _ rfl)) }

section Boundary

variable {S : ShortComplex D} (hS : S.ShortExact) {T : C}

variable (adj) in
/-- The class of degree one of a section of the quotient. -/
def boundary (y : T ⟶ F.obj S.X₃) : Ext (L.obj T) S.X₁ 1 :=
  (Ext.mk₀ ((adj.homEquiv _ _).symm y)).comp hS.extClass (zero_add 1)

omit [Abelian C] [HasExt.{w} C] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] in
theorem boundary_comp {T' : C} (p : T' ⟶ T) (y : T ⟶ F.obj S.X₃) :
    boundary adj hS (p ≫ y) = (Ext.mk₀ (L.map p)).comp (boundary adj hS y) (zero_add 1) := by
  rw [boundary, boundary, adj.homEquiv_naturality_left_symm, Ext.mk₀_comp_mk₀_assoc]

omit [Abelian C] [HasExt.{w} C] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] in
theorem boundary_map {I : ShortComplex D} (hI : I.ShortExact) (τ : S ⟶ I) (y : T ⟶ F.obj S.X₃) :
    boundary adj hI (y ≫ F.map τ.τ₃) =
      (boundary adj hS y).comp (Ext.mk₀ τ.τ₁) (add_zero 1) := by
  rw [boundary, boundary, adj.homEquiv_naturality_right_symm, Ext.comp_assoc_of_third_deg_zero,
    hS.extClass_naturality hI, Ext.mk₀_comp_mk₀_assoc]

omit [HasExt.{w} C] [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
theorem boundary_eq_iff {y z : T ⟶ F.obj S.X₃} :
    boundary adj hS y = boundary adj hS z ↔ ∃ v : T ⟶ F.obj S.X₂, v ≫ F.map S.g = y - z := by
  have := adj.right_adjoint_additive
  have h : boundary adj hS y = boundary adj hS z ↔
      (Ext.mk₀ ((adj.homEquiv _ _).symm (y - z))).comp hS.extClass (zero_add 1) = 0 := by
    rw [← sub_eq_zero, ← adj.homAddEquiv_symm_apply, map_sub, sub_eq_add_neg _ ((_ : _ ≃+ _) z),
      Ext.mk₀_add, Ext.mk₀_neg, Ext.add_comp, Ext.neg_comp, ← sub_eq_add_neg]
    rfl
  rw [h]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ _ hS _ _ h
    obtain ⟨v, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [Ext.mk₀_comp_mk₀] at hx
    exact ⟨adj.homEquiv _ _ v, by
      rw [← adj.homEquiv_naturality_right, (Ext.mk₀_bijective _ _).1 hx, Equiv.apply_symm_apply]⟩
  · rintro ⟨v, hv⟩
    rw [← hv, adj.homEquiv_naturality_right_symm, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

end Boundary

/-- The morphisms from the objects of `G` lift along epimorphisms after a cover. -/
def LiftsLocally (G : ObjectProperty C) : Prop :=
  ∀ ⦃T X Y : C⦄, G T → ∀ (e : X ⟶ Y) [Epi e] (y : T ⟶ Y), ∃ (T' : C) (p : T' ⟶ T) (l : T' ⟶ X),
    G T' ∧ Epi p ∧ l ≫ e = p ≫ y

/-- **The Gysin sequence.** Let `E` be a sequence of four terms that maps to the direct image of a
short exact sequence. If its last term describes the classes of degree one locally, its class is the
connecting map. -/
theorem isGysin [EnoughInjectives D] (hG : G.IsSeparating) (hG' : LiftsLocally G)
    {S : ShortComplex D} (hS : S.ShortExact) (h : IsPushAcyclic L G 1 S.X₁) {E : TwoExtension R K}
    {k : K ⟶ F.obj S.X₁} [IsIso k] {a : E.A ⟶ F.obj S.X₂} {b : E.B ⟶ F.obj S.X₃}
    (hka : E.i ≫ a = k ≫ F.map S.f) (hab : E.p ≫ E.j ≫ b = a ≫ F.map S.g)
    (h₁ : ∀ T, G T → ∀ x : Ext (L.obj T) S.X₁ 1, ∃ (T' : C) (p : T' ⟶ T) (y : T' ⟶ E.B), G T' ∧
      Epi p ∧ boundary adj hS (y ≫ b) = (Ext.mk₀ (L.map p)).comp x (zero_add 1))
    (h₂ : ∀ T, G T → ∀ y : T ⟶ E.B, boundary adj hS (y ≫ b) = 0 → y ≫ E.q = 0) :
    IsGysin adj S.X₁ E k := by
  have := adj.rightAdjoint_preservesLimits
  have := adj.right_adjoint_additive
  have := hS.mono_f
  have := hS.epi_g
  let J : InjectivePresentation S.X₂ := Classical.arbitrary _
  let I := ShortComplex.mk _ _ (cokernel.condition (S.f ≫ J.f))
  have hI : I.ShortExact := { exact := ShortComplex.exact_cokernel (S.f ≫ J.f) }
  have : Injective I.X₂ := J.injective
  have : Mono (F.map I.f) := inferInstance
  have hF : (ShortComplex.mk (F.map I.f) (F.map I.g)
      (by rw [← F.map_comp, I.zero, F.map_zero])).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (isLimitForkMapOfIsLimit' F I.zero hI.fIsKernel)
  have key := isGysin_of_injective (adj := adj) hG hI h hF
  let c : S.X₃ ⟶ I.X₃ := hS.exact.desc (J.f ≫ I.g) (by rw [← Category.assoc]; exact I.zero)
  have hc : S.g ≫ c = J.f ≫ I.g := hS.exact.g_desc _ _
  have := E.shortExact_left.epi_g
  have : Epi E.p := E.shortExact_left.epi_g
  have := E.shortExact_right.epi_g
  have hab' : E.p ≫ E.j ≫ b ≫ F.map c = (a ≫ F.map J.f) ≫ F.map I.g := by
    rw [reassoc_of% hab, ← F.map_comp, hc, F.map_comp, Category.assoc]
  let r : R ⟶ cokernel (F.map I.g) := E.shortExact_right.exact.desc
    (b ≫ F.map c ≫ cokernel.π _) (by
      dsimp
      rw [← cancel_epi E.p, comp_zero, reassoc_of% hab', cokernel.condition, comp_zero, comp_zero])
  have hr : E.q ≫ r = b ≫ F.map c ≫ cokernel.π _ := E.shortExact_right.exact.g_desc _ _
  let τ : S ⟶ I := ⟨𝟙 _, J.f, c, (Category.id_comp _), hc.symm⟩
  have hτ : ∀ {T : C} (y : T ⟶ F.obj S.X₃), boundary adj hI (y ≫ F.map c) = boundary adj hS y :=
    fun y => (boundary_map hS hI τ y).trans (Ext.comp_mk₀_id _)
  have : Mono r := Preadditive.mono_of_cancel_zero r fun {P} g hg => hG _ _ fun T hT f => by
    obtain ⟨T₁, p₁, y, hT₁, hp₁, hy⟩ := hG' hT E.q (f ≫ g)
    have hyr : (y ≫ b ≫ F.map c) ≫ cokernel.π (F.map I.g) = 0 := by
      rw [Category.assoc, Category.assoc, ← hr, reassoc_of% hy, hg, comp_zero, comp_zero]
    obtain ⟨T₂, p₂, v, hT₂, hp₂, hv⟩ := hG' hT₁ (Abelian.factorThruImage (F.map I.g))
      (kernel.lift _ _ hyr)
    have hv' : v ≫ F.map I.g = p₂ ≫ y ≫ b ≫ F.map c := by
      rw [← Abelian.image.fac (F.map I.g), reassoc_of% hv]
      exact congrArg _ (kernel.lift_ι _ _ hyr)
    have h₀ : boundary adj hI (0 : T₂ ⟶ _) = 0 := by
      rw [boundary, adj.homAddEquiv_symm_zero, Ext.mk₀_zero, Ext.zero_comp]
    have := h₂ T₂ hT₂ (p₂ ≫ y) (by
      rw [← hτ, ← h₀, boundary_eq_iff]
      exact ⟨v, by rw [hv', sub_zero, Category.assoc, Category.assoc]⟩)
    rw [Category.assoc, hy] at this
    rw [comp_zero, ← cancel_epi p₁, ← cancel_epi p₂, this, comp_zero, comp_zero]
  have : Epi r := epi_of_isSeparating hG r fun T hT f => by
    obtain ⟨T₁, p₁, z, hT₁, hp₁, hz⟩ := hG' hT (cokernel.π (F.map I.g)) f
    obtain ⟨T₂, p₂, y, hT₂, hp₂, hy⟩ := h₁ T₁ hT₁ (boundary adj hI z)
    rw [← boundary_comp, ← hτ, boundary_eq_iff] at hy
    obtain ⟨v, hv⟩ := hy
    refine ⟨T₂, p₂ ≫ p₁, y ≫ E.q, inferInstance, ?_⟩
    have := congrArg (· ≫ cokernel.π (F.map I.g)) hv
    rw [Category.assoc, cokernel.condition, comp_zero, Preadditive.sub_comp, eq_comm, sub_eq_zero,
      Category.assoc, Category.assoc, Category.assoc, hz, ← hr] at this
    rw [Category.assoc, this, Category.assoc]
  have : IsIso r := isIso_of_mono_of_epi r
  have hka' : E.i ≫ a ≫ F.map J.f = k ≫ F.map I.f := by
    rw [reassoc_of% hka, ← F.map_comp]
  have := key.of_iso (E' := E) k r (TwoExtension.extClass_comp hka'
    (hab'.trans (congrArg _ (Abelian.image.fac _).symm)) (hr.trans (Category.assoc _ _ _).symm))
  rwa [Category.comp_id] at this

end StatementNotions.EtaleCohomology
