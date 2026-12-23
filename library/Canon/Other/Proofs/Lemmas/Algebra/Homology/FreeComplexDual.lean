import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Abel

/-!
# Maps of free complexes and their effect on cochains

Elementwise complexes of abelian groups in natural degrees. A chain map that respects filtrations
and is an isomorphism on the homology of each layer is one on homology, and a chain map of free
complexes that is one on homology gives a bijection on cohomology classes with any coefficients.
-/

namespace Canon

/-- A chain complex of abelian groups in natural degrees, given by its elements, with a
differential between any two degrees that vanishes unless it lowers the degree by one. -/
structure ElementComplex where
  /-- The group of a degree. -/
  X : ℕ → Type
  /-- The group structure. -/
  [addCommGroup : ∀ n, AddCommGroup (X n)]
  /-- The differential. -/
  d : ∀ i j, X i →+ X j
  shape : ∀ i j, j + 1 ≠ i → d i j = 0
  d_d : ∀ i j k (x : X i), d j k (d i j x) = 0

instance (C : ElementComplex) (n : ℕ) : AddCommGroup (C.X n) := C.addCommGroup n

namespace ElementComplex

variable {C S T : ElementComplex}

/-- A cycle: every differential vanishes on it. -/
def IsCycle (C : ElementComplex) {n : ℕ} (z : C.X n) : Prop := ∀ j, C.d n j z = 0

/-- A boundary: the differential of an element one degree higher. -/
def IsBoundary (C : ElementComplex) {n : ℕ} (z : C.X n) : Prop := ∃ b, C.d (n + 1) n b = z

theorem isCycle_zero (n : ℕ) : C.IsCycle (0 : C.X n) := fun _ => map_zero _

theorem IsCycle.sub {n : ℕ} {z w : C.X n} (hz : C.IsCycle z) (hw : C.IsCycle w) :
    C.IsCycle (z - w) := fun j => by rw [map_sub, hz j, hw j, sub_zero]

theorem IsBoundary.isCycle {n : ℕ} {z : C.X n} (hz : C.IsBoundary z) : C.IsCycle z := by
  obtain ⟨b, rfl⟩ := hz
  exact fun j => C.d_d _ _ _ _

/-- An element in degree zero is a cycle. -/
theorem isCycle_degree_zero (z : C.X 0) : C.IsCycle z := fun j => by
  rw [C.shape 0 j (Nat.succ_ne_zero j), AddMonoidHom.zero_apply]

/-- A chain map of elementwise complexes. -/
structure Hom (S C : ElementComplex) where
  /-- The map in a degree. -/
  f : ∀ n, S.X n →+ C.X n
  comm : ∀ i j x, f j (S.d i j x) = C.d i j (f i x)

theorem Hom.isCycle (Φ : Hom S C) {n : ℕ} {z : S.X n} (hz : S.IsCycle z) :
    C.IsCycle (Φ.f n z) := fun j => by rw [← Φ.comm, hz j, map_zero]

/-- The composite of chain maps. -/
def Hom.comp (Ψ : Hom C T) (Φ : Hom S C) : Hom S T where
  f n := (Ψ.f n).comp (Φ.f n)
  comm i j x := by simp [Φ.comm, Ψ.comm]

/-- A chain map is an isomorphism on homology: every cycle is the image of a cycle up to a
boundary, and a cycle whose image is a boundary is a boundary. -/
structure Hom.IsHomologyIso (Φ : Hom S C) : Prop where
  surj : ∀ {n} (z : C.X n), C.IsCycle z → ∃ s, S.IsCycle s ∧ C.IsBoundary (z - Φ.f n s)
  inj : ∀ {n} (s : S.X n), S.IsCycle s → C.IsBoundary (Φ.f n s) → S.IsBoundary s

/-- Composites of isomorphisms on homology are isomorphisms on homology. -/
theorem Hom.IsHomologyIso.comp {Ψ : Hom C T} {Φ : Hom S C} (hΨ : Ψ.IsHomologyIso)
    (hΦ : Φ.IsHomologyIso) : (Ψ.comp Φ).IsHomologyIso := by
  refine ⟨fun {n} z hz => ?_, fun {n} s hs h => hΦ.inj s hs (hΨ.inj _ (Φ.isCycle hs) h)⟩
  obtain ⟨c, hc, b, hb⟩ := hΨ.surj z hz
  obtain ⟨s, hs, a, ha⟩ := hΦ.surj c hc
  refine ⟨s, hs, b + Ψ.f _ a, ?_⟩
  rw [map_add, hb, ← Ψ.comm, ha, map_sub]
  exact sub_add_sub_cancel _ _ _

/-- An increasing filtration by subcomplexes that starts at zero and exhausts each degree. -/
structure Filtration (C : ElementComplex) where
  /-- The steps of the filtration. -/
  F : ℕ → ∀ n, AddSubgroup (C.X n)
  F_zero : ∀ n, F 0 n = ⊥
  mono : ∀ r n, F r n ≤ F (r + 1) n
  d_mem : ∀ r i j x, x ∈ F r i → C.d i j x ∈ F r j
  exhaustive : ∀ n x, ∃ r, x ∈ F r n

/-- A filtered chain map that is onto and one-to-one on the homology of every layer is an
isomorphism on homology. -/
theorem Hom.isHomologyIso_of_filtration (Φ : Hom S C) (FS : Filtration S) (FC : Filtration C)
    (hmap : ∀ r n s, s ∈ FS.F r n → Φ.f n s ∈ FC.F r n)
    (hsurj : ∀ r n y, y ∈ FC.F (r + 1) n → (∀ j, C.d n j y ∈ FC.F r j) →
      ∃ s ∈ FS.F (r + 1) n, ∃ b ∈ FC.F (r + 1) (n + 1),
        y - Φ.f n s - C.d (n + 1) n b ∈ FC.F r n)
    (hinj : ∀ r n s, s ∈ FS.F (r + 1) n → ∀ b ∈ FC.F (r + 1) (n + 1),
      Φ.f n s - C.d (n + 1) n b ∈ FC.F r n → s ∈ FS.F r n) :
    Φ.IsHomologyIso := by
  have key : ∀ r,
      (∀ n z, z ∈ FC.F r n → C.IsCycle z → ∃ s ∈ FS.F r n, S.IsCycle s ∧
        ∃ b ∈ FC.F r (n + 1), z - Φ.f n s = C.d (n + 1) n b) ∧
      ∀ n s, s ∈ FS.F r n → S.IsCycle s →
        (∃ b ∈ FC.F r (n + 1), C.d (n + 1) n b = Φ.f n s) →
        ∃ t ∈ FS.F r (n + 1), S.d (n + 1) n t = s := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun n z hz _ => ⟨0, zero_mem _, S.isCycle_zero n, 0, zero_mem _, ?_⟩,
        fun n s hs _ _ => ⟨0, zero_mem _, ?_⟩⟩
      · rw [FC.F_zero, AddSubgroup.mem_bot] at hz
        simp [hz]
      · rw [FS.F_zero, AddSubgroup.mem_bot] at hs
        simp [hs]
    | succ r ih =>
      refine ⟨fun n z hz hzc => ?_, fun n s hs hsc hb => ?_⟩
      · obtain ⟨s, hs, b, hb, hy⟩ := hsurj r n z hz fun j => by rw [hzc j]; exact zero_mem _
        have hds : ∀ j, C.d n j (z - Φ.f n s - C.d (n + 1) n b) = -Φ.f j (S.d n j s) :=
          fun j => by rw [map_sub, map_sub, hzc j, C.d_d, ← Φ.comm, sub_zero, zero_sub]
        obtain ⟨s', hs', hs'd⟩ : ∃ s' ∈ FS.F r n, ∀ j, S.d n j s' = S.d n j s := by
          rcases n with - | m
          · exact ⟨0, zero_mem _, fun j => by rw [map_zero, S.isCycle_degree_zero s j]⟩
          set y := z - Φ.f (m + 1) s - C.d (m + 1 + 1) (m + 1) b with hydef
          have hmem : S.d (m + 1) m s ∈ FS.F r m :=
            hinj r m _ (FS.d_mem _ _ _ _ hs) (-y) (neg_mem (FC.mono _ _ hy)) (by
              rw [map_neg, hds, neg_neg, sub_self]; exact zero_mem _)
          obtain ⟨s', hs', hd'⟩ := ih.2 m _ hmem (fun j => S.d_d _ _ _ _)
            ⟨-y, neg_mem hy, by rw [map_neg, hds, neg_neg]⟩
          refine ⟨s', hs', fun j => ?_⟩
          rcases eq_or_ne j m with rfl | hj
          · exact hd'
          · simp [S.shape (m + 1) j (by omega)]
        set y := z - Φ.f n s - C.d (n + 1) n b with hydef
        have hcyc : C.IsCycle (y + Φ.f n s') := fun j => by
          rw [map_add, hds, ← Φ.comm, hs'd, neg_add_cancel]
        obtain ⟨s'', hs'', hc'', b'', hb'', he⟩ :=
          ih.1 n _ (add_mem hy (hmap r n s' hs')) hcyc
        refine ⟨s - s' + s'', add_mem (sub_mem hs (FS.mono _ _ hs')) (FS.mono _ _ hs''),
          fun j => ?_, b + b'', add_mem hb (FC.mono _ _ hb''), ?_⟩
        · rw [map_add, map_sub, hs'd, sub_self, zero_add, hc'' j]
        · rw [map_add (C.d _ _), ← he, hydef, map_add, map_sub]
          abel
      · obtain ⟨b, hb, hbs⟩ := hb
        have hsr : s ∈ FS.F r n := hinj r n s hs b hb (by rw [hbs, sub_self]; exact zero_mem _)
        obtain ⟨s₁, hs₁, b₁, hb₁, hy⟩ := hsurj r (n + 1) b hb fun j => by
          rcases eq_or_ne j n with rfl | hj
          · rw [hbs]; exact hmap r _ s hsr
          · simp [C.shape (n + 1) j (by omega)]
        set y := b - Φ.f (n + 1) s₁ - C.d (n + 1 + 1) (n + 1) b₁ with hydef
        have hdy : C.d (n + 1) n y = Φ.f n (s - S.d (n + 1) n s₁) := by
          rw [hydef, map_sub, map_sub, C.d_d, sub_zero, hbs, map_sub, Φ.comm]
        have hmem : S.d (n + 1) n s₁ ∈ FS.F r n := by
          refine hinj r n _ (FS.d_mem _ _ _ _ hs₁) (b - y) (sub_mem hb (FC.mono _ _ hy)) ?_
          rw [map_sub, hdy, hbs, map_sub, sub_sub_cancel, sub_self]
          exact zero_mem _
        obtain ⟨t, ht, htd⟩ := ih.2 n _ (sub_mem hsr hmem)
          (hsc.sub (IsBoundary.isCycle ⟨s₁, rfl⟩)) ⟨y, hy, hdy⟩
        exact ⟨s₁ + t, add_mem hs₁ (FS.mono _ _ ht),
          by rw [map_add, htd, add_sub_cancel]⟩
  have mono' : ∀ {D : ElementComplex} (FD : Filtration D) {r r' n : ℕ}, r ≤ r' →
      FD.F r n ≤ FD.F r' n := fun {D} FD {r r' n} h =>
    monotone_nat_of_le_succ (f := fun q => FD.F q n) (fun q => FD.mono q n) h
  refine ⟨fun {n} z hz => ?_, fun {n} s hs h => ?_⟩
  · obtain ⟨r, hr⟩ := FC.exhaustive n z
    obtain ⟨s, -, hs, b, -, hb⟩ := (key r).1 n z hr hz
    exact ⟨s, hs, b, hb.symm⟩
  · obtain ⟨b, hb⟩ := h
    obtain ⟨r, hr⟩ := FS.exhaustive n s
    obtain ⟨r', hr'⟩ := FC.exhaustive (n + 1) b
    obtain ⟨t, -, ht⟩ := (key (max r r')).2 n s (mono' FS (le_max_left _ _) hr) hs
      ⟨b, mono' FC (le_max_right _ _) hr', hb⟩
    exact ⟨t, ht⟩

/-- The elements `gen i` are free generators: a homomorphism is given by any values on them and
determined by them. -/
structure IsFreeOn {M : Type} [AddCommGroup M] {ι : Type} (gen : ι → M) : Prop where
  exists_hom : ∀ {N : Type} [AddCommGroup N] (v : ι → N), ∃ φ : M →+ N, ∀ i, φ (gen i) = v i
  ext : ∀ {N : Type} [AddCommGroup N] {φ ψ : M →+ N}, (∀ i, φ (gen i) = ψ (gen i)) → φ = ψ

/-- Every group of the complex has free generators. -/
def IsFree (C : ElementComplex) : Prop :=
  ∀ n, ∃ (ι : Type) (gen : ι → C.X n), IsFreeOn gen

/-- A partial contraction in degree `m` turns each element of degree `m + 1` into a cycle. -/
theorem isCycle_sub_contraction (m : ℕ) (H : C.X m →+ C.X (m + 1))
    (hH : ∀ z, C.IsCycle z → C.d (m + 1) m (H z) = z) (x : C.X (m + 1)) :
    C.IsCycle (x - H (C.d (m + 1) m x)) := fun j => by
  rcases eq_or_ne j m with rfl | hj
  · rw [map_sub, hH _ (IsBoundary.isCycle ⟨x, rfl⟩), sub_self]
  · simp [C.shape (m + 1) j (by omega)]

/-- In a free complex without homology every homomorphism that vanishes on boundaries factors
through the differential. -/
theorem exists_eq_comp_d_of_acyclic (hfree : IsFree C)
    (hac : ∀ {n} (z : C.X n), C.IsCycle z → C.IsBoundary z) {G : Type} [AddCommGroup G]
    (n : ℕ) (f : C.X n →+ G) (hf : ∀ b, f (C.d (n + 1) n b) = 0) :
    ∃ g : C.X (n - 1) →+ G, f = g.comp (C.d n (n - 1)) := by
  have key : ∀ m, ∃ H : C.X m →+ C.X (m + 1),
      ∀ z, C.IsCycle z → C.d (m + 1) m (H z) = z := by
    intro m
    induction m with
    | zero =>
      obtain ⟨ι, gen, hgen⟩ := hfree 0
      choose c hc using fun i => hac (gen i) (C.isCycle_degree_zero _)
      obtain ⟨H, hH⟩ := hgen.exists_hom c
      exact ⟨H, fun z _ => DFunLike.congr_fun
        (hgen.ext (φ := (C.d (0 + 1) 0).comp H) (ψ := AddMonoidHom.id _) fun i => by
          simpa [hH] using hc i) z⟩
    | succ m ih =>
      obtain ⟨H, hH⟩ := ih
      obtain ⟨ι, gen, hgen⟩ := hfree (m + 1)
      choose c hc using fun i => hac _ (isCycle_sub_contraction m H hH (gen i))
      obtain ⟨H', hH'⟩ := hgen.exists_hom c
      refine ⟨H', fun z hz => ?_⟩
      have := DFunLike.congr_fun (hgen.ext (φ := (C.d (m + 1 + 1) (m + 1)).comp H')
        (ψ := AddMonoidHom.id _ - H.comp (C.d (m + 1) m)) fun i => by simpa [hH'] using hc i) z
      simpa [hz m] using this
  rcases n with - | m
  · refine ⟨0, AddMonoidHom.ext fun x => ?_⟩
    obtain ⟨b, rfl⟩ := hac x (C.isCycle_degree_zero x)
    simpa using hf b
  obtain ⟨H, hH⟩ := key m
  refine ⟨f.comp H, AddMonoidHom.ext fun x => ?_⟩
  obtain ⟨b, hb⟩ := hac _ (isCycle_sub_contraction m H hH x)
  have := congrArg f hb
  rw [hf, map_sub, eq_comm, sub_eq_zero] at this
  exact this

/-- The mapping cone of a chain map: the target plus the source moved up by one degree, its
degree zero repeated in degree zero. -/
abbrev cone (Φ : Hom S C) [Subsingleton (S.X 0)] : ElementComplex where
  X n := C.X n × S.X (n - 1)
  d := fun i => match i with
    | 0 => fun _ => 0
    | i + 1 => fun j => if h : j = i then by
        subst h
        exact ((C.d (j + 1) j).comp (AddMonoidHom.fst _ _) +
          (Φ.f j).comp (AddMonoidHom.snd (C.X (j + 1)) (S.X j))).prod
          (-(S.d j (j - 1)).comp (AddMonoidHom.snd _ _))
      else 0
  shape i j h := by
    rcases i with - | i
    · rfl
    · exact dif_neg fun e => h (by rw [e])
  d_d i j k x := by
    rcases i with - | i
    · exact map_zero _
    by_cases hij : j = i
    · subst hij
      rcases j with - | j
      · rfl
      by_cases hjk : k = j
      · subst hjk
        simp only [dif_pos]
        refine Prod.ext ?_ ?_ <;> simp [← Φ.comm, S.d_d, C.d_d]
      · simp [hjk]
    · simp [hij]

theorem cone_d_apply (Φ : Hom S C) [Subsingleton (S.X 0)] (n : ℕ) (x : C.X (n + 1) × S.X n) :
    (cone Φ).d (n + 1) n x = (C.d (n + 1) n x.1 + Φ.f n x.2, -S.d n (n - 1) x.2) := by
  simp only [dif_pos]
  rfl

theorem isFree_cone (Φ : Hom S C) [Subsingleton (S.X 0)] (hS : IsFree S) (hC : IsFree C) :
    IsFree (cone Φ) := fun n => by
  obtain ⟨ι, gen, hgen⟩ := hC n
  obtain ⟨κ, gen', hgen'⟩ := hS (n - 1)
  refine ⟨ι ⊕ κ, Sum.elim (fun i => (gen i, 0)) fun i => (0, gen' i), ⟨fun v => ?_, ?_⟩⟩
  · obtain ⟨φ, hφ⟩ := hgen.exists_hom (v ∘ Sum.inl)
    obtain ⟨ψ, hψ⟩ := hgen'.exists_hom (v ∘ Sum.inr)
    exact ⟨φ.coprod ψ, fun i => by cases i <;> simp [hφ, hψ]⟩
  · intro N _ φ ψ h
    have h₁ := hgen.ext (φ := φ.comp (AddMonoidHom.inl _ _))
      (ψ := ψ.comp (AddMonoidHom.inl _ _)) fun i => h (.inl i)
    have h₂ := hgen'.ext (φ := φ.comp (AddMonoidHom.inr _ _))
      (ψ := ψ.comp (AddMonoidHom.inr _ _)) fun i => h (.inr i)
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨a, b⟩ := x
    rw [show ((a, b) : C.X n × S.X (n - 1)) = (a, 0) + (0, b) by simp, map_add, map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun h₁ a) (DFunLike.congr_fun h₂ b)

/-- The cone of an isomorphism on homology has no homology. -/
theorem Hom.IsHomologyIso.cone_acyclic {Φ : Hom S C} [Subsingleton (S.X 0)]
    (hΦ : Φ.IsHomologyIso) {n : ℕ} (z : (cone Φ).X n) (hz : (cone Φ).IsCycle z) :
    (cone Φ).IsBoundary z := by
  rcases n with - | m
  · change C.X 0 × S.X 0 at z
    obtain ⟨c, s⟩ := z
    obtain ⟨t, -, b, hb⟩ := hΦ.surj c (C.isCycle_degree_zero c)
    refine ⟨((b, 0) : C.X 1 × S.X 0), ?_⟩
    rw [cone_d_apply]
    refine Prod.ext ?_ (@Subsingleton.elim _ ‹Subsingleton (S.X 0)› _ _)
    simpa [Subsingleton.elim t 0] using hb
  · change C.X (m + 1) × S.X m at z
    obtain ⟨c, s⟩ := z
    have h := hz m
    rw [cone_d_apply, Prod.mk_eq_zero, neg_eq_zero] at h
    replace h : C.d (m + 1) m c + Φ.f m s = 0 ∧ S.d m (m - 1) s = 0 := h
    have hsc : S.IsCycle s := fun j => by
      rcases eq_or_ne (j + 1) m with rfl | hj
      · simpa using h.2
      · simp [S.shape m j hj]
    obtain ⟨t, ht⟩ := hΦ.inj s hsc ⟨-c, by rw [map_neg, neg_eq_of_add_eq_zero_right h.1]⟩
    have hcyc : C.IsCycle (c + Φ.f (m + 1) t) := fun j => by
      rcases eq_or_ne j m with rfl | hj
      · rw [map_add, ← Φ.comm, ht, h.1]
      · simp [C.shape (m + 1) j (by omega)]
    obtain ⟨u, hu, b, hb⟩ := hΦ.surj _ hcyc
    refine ⟨((b, u - t) : C.X (m + 1 + 1) × S.X (m + 1)), ?_⟩
    rw [cone_d_apply]
    refine Prod.ext ?_ ?_
    · show C.d (m + 1 + 1) (m + 1) b + Φ.f (m + 1) (u - t) = c
      rw [hb, map_sub]
      abel
    · show -S.d (m + 1) m (u - t) = s
      rw [map_sub, hu m, ht, zero_sub, neg_neg]

variable {G : Type} [AddCommGroup G] {Φ : Hom S C} [Subsingleton (S.X 0)]

/-- An isomorphism on homology of free complexes reflects coboundaries. -/
theorem Hom.IsHomologyIso.exists_eq_comp_d (hΦ : Φ.IsHomologyIso) (hS : IsFree S) (hC : IsFree C)
    (n : ℕ) (f : C.X n →+ G) (hf : ∀ b, f (C.d (n + 1) n b) = 0) (g : S.X (n - 1) →+ G)
    (hg : ∀ s, f (Φ.f n s) = g (S.d n (n - 1) s)) :
    ∃ a : C.X (n - 1) →+ G, f = a.comp (C.d n (n - 1)) := by
  obtain ⟨a, ha⟩ := exists_eq_comp_d_of_acyclic (isFree_cone Φ hS hC)
    (fun z => hΦ.cone_acyclic z) n (f.coprod g) fun b => by
      show f.coprod g ((cone Φ).d (n + 1) n b) = 0
      rw [cone_d_apply]
      simp [hf, hg]
  rcases n with - | m
  · refine ⟨0, AddMonoidHom.ext fun x => ?_⟩
    have := DFunLike.congr_fun ha ((x, 0) : C.X 0 × S.X 0)
    simpa [(cone Φ).shape 0 0 (Nat.succ_ne_zero 0)] using this
  · refine ⟨a.comp (AddMonoidHom.inl (C.X m) (S.X (m - 1))), AddMonoidHom.ext fun x => ?_⟩
    have := DFunLike.congr_fun ha ((x, 0) : C.X (m + 1) × S.X m)
    refine Eq.trans ?_ (this.trans ?_)
    · simp
    · show a ((cone Φ).d (m + 1) m (x, 0)) = _
      rw [cone_d_apply]
      simp

/-- Through an isomorphism on homology of free complexes every cocycle is a pulled back cocycle
up to a coboundary. -/
theorem Hom.IsHomologyIso.exists_cocycle (hΦ : Φ.IsHomologyIso) (hS : IsFree S) (hC : IsFree C)
    (n : ℕ) (g : S.X n →+ G) (hg : ∀ s, g (S.d (n + 1) n s) = 0) :
    ∃ (f : C.X n →+ G) (b : S.X (n - 1) →+ G), (∀ c, f (C.d (n + 1) n c) = 0) ∧
      ∀ s, f (Φ.f n s) = g s + b (S.d n (n - 1) s) := by
  obtain ⟨a, ha⟩ := exists_eq_comp_d_of_acyclic (isFree_cone Φ hS hC)
    (fun z => hΦ.cone_acyclic z) (n + 1) (g.comp (AddMonoidHom.snd (C.X (n + 1)) (S.X n)))
    fun b => by
      show g ((cone Φ).d (n + 1 + 1) (n + 1) b).2 = 0
      rw [cone_d_apply]
      simp [hg]
  refine ⟨a.comp (AddMonoidHom.inl (C.X n) (S.X (n - 1))),
    a.comp (AddMonoidHom.inr (C.X n) (S.X (n - 1))), fun c => ?_, fun s => ?_⟩
  · have := DFunLike.congr_fun ha ((c, 0) : C.X (n + 1) × S.X n)
    refine Eq.trans ?_ (this.symm.trans (by simp))
    show a _ = a ((cone Φ).d (n + 1) n (c, 0))
    rw [cone_d_apply]
    simp
  · have h := DFunLike.congr_fun ha ((0, s) : C.X (n + 1) × S.X n)
    change g s = a ((cone Φ).d (n + 1) n (0, s)) at h
    rw [cone_d_apply] at h
    rw [h]
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply, map_zero,
      zero_add, ← map_add, Prod.mk_add_mk, neg_add_cancel, add_zero]

end ElementComplex

end Canon
