/-
The framed automorphisms that die when the last hole is filled, and the loop of such a one.
-/
import Canon.Lemmas.StableMappingClass.Closing.DiscSystem
import Canon.Lemmas.StableMappingClass.Closing.NormalForm

/-!
# Pushes of the last hole

A framed automorphism of `holedGroup g (p + 1)` that becomes the identity on filling the last hole
has a loop in `holedGroup g p`, the filled conjugator of the last hole; this is a homomorphism,
natural in maps of holes that keep the last one apart.

## Main definitions

* `StableMappingClass.Closing.fillMap p`, `addLastMap θ`: the maps of holes.
* `StableMappingClass.Closing.fillKernel g p`, `pushLoop g p`: the kernel and the loop.
* `StableMappingClass.Closing.holeTwist g p k`: the twist about the hole `k`.
-/

noncomputable section

namespace StableMappingClass.Closing

variable {g p q : ℕ}

/-- Filling the last hole. -/
def fillMap (p : ℕ) : Fin (p + 1) →o Fin (p + 2) := skipMap p (Fin.last (p + 1))

/-- The map of holes of filling the last one. -/
@[simp]
theorem fillMap_apply (x : Fin (p + 1)) : fillMap p x = x.castSucc := by
  simp [fillMap, skipMap]

/-- A map of holes with one more hole kept apart at the end. -/
def addLastMap (θ : Fin (q + 1) →o Fin (p + 1)) : Fin (q + 2) →o Fin (p + 2) :=
  ⟨Fin.lastCases (Fin.last _) fun x => (θ x).castSucc, fun a b hab => by
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · simp
    · exact absurd hab (by simp [Fin.le_def]; omega)
    · simp [Fin.le_last]
    · simpa using θ.monotone (by simpa using hab)⟩

/-- The added hole goes to the added hole. -/
@[simp]
theorem addLastMap_last (θ : Fin (q + 1) →o Fin (p + 1)) :
    addLastMap θ (Fin.last (q + 1)) = Fin.last (p + 1) := by
  change Fin.lastCases (motive := fun _ => Fin (p + 2)) _ _ (Fin.last (q + 1)) = _
  rw [Fin.lastCases_last]

/-- The other holes go as before. -/
@[simp]
theorem addLastMap_castSucc (θ : Fin (q + 1) →o Fin (p + 1)) (x : Fin (q + 1)) :
    addLastMap θ x.castSucc = (θ x).castSucc := by
  change Fin.lastCases (motive := fun _ => Fin (p + 2)) _ _ x.castSucc = _
  rw [Fin.lastCases_castSucc]

/-- Filling commutes with adding a hole at the end. -/
theorem addLastMap_comp_fillMap (θ : Fin (q + 1) →o Fin (p + 1)) :
    (addLastMap θ).comp (fillMap q) = (fillMap p).comp θ :=
  OrderHom.ext _ _ (funext fun x => by simp)

/-- Filling kills the loop of the last hole. -/
@[simp]
theorem holedMap_fillMap_last :
    holedMap g (fillMap p) (circle g (p + 1) (Fin.last (p + 1))) = 1 := by
  rw [holedMap_circle]
  refine List.prod_eq_one fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  simp [Fin.ext_iff] at hx
  omega

/-- Filling keeps the loops of the other holes. -/
theorem holedMap_fillMap_castSucc (i : Fin (p + 1)) :
    holedMap g (fillMap p) (circle g (p + 1) i.castSucc) = circle g p i := by
  have h : fibre (fillMap p) i.castSucc = [i] :=
    (pairwise_fibre _ _).eq_of_mem_iff (List.pairwise_singleton _ _) fun x => by simp
  rw [holedMap_circle, fibreProd, h, List.map_singleton, List.prod_singleton]

/-- The framed automorphisms that die on filling the last hole. -/
abbrev fillKernel (g p : ℕ) : Subgroup (framedAut g (p + 1)) :=
  (framedMap g (fillMap p)).ker

/-- An automorphism in the kernel is invisible after filling. -/
theorem holedMap_fill_apply {s : framedAut g (p + 1)} (hs : s ∈ fillKernel g p)
    (x : holedGroup g (p + 1)) :
    holedMap g (fillMap p) (s.1.right x) = holedMap g (fillMap p) x := by
  rw [← transportEnd_holedMap, ← framedMap_right, MonoidHom.mem_ker.1 hs]
  rfl

/-- The conjugators of the other holes of an automorphism in the kernel are filled to one. -/
theorem holedMap_fill_left {s : framedAut g (p + 1)} (hs : s ∈ fillKernel g p) (i : Fin (p + 1)) :
    holedMap g (fillMap p) (s.1.left i.castSucc) = 1 := by
  rw [← fillMap_apply, ← framedMap_left, MonoidHom.mem_ker.1 hs]
  rfl

/-- **The loop of a push.** -/
def pushLoop (g p : ℕ) : fillKernel g p →* holedGroup g p :=
  MonoidHom.mk' (fun s => holedMap g (fillMap p) (s.1.1.left (Fin.last (p + 1)))) fun s t => by
    simp [holedMap_fill_apply s.2]

/-- The value of the loop. -/
theorem pushLoop_apply (s : fillKernel g p) :
    pushLoop g p s = holedMap g (fillMap p) (s.1.1.left (Fin.last (p + 1))) := rfl

/-- Conjugation by an automorphism moves the loop by its filling. -/
theorem pushLoop_conj (h : framedAut g (p + 1)) (s : fillKernel g p) :
    pushLoop g p ⟨h * s.1 * h⁻¹, (MonoidHom.normal_ker _).conj_mem _ s.2 h⟩ =
      holedMap g (fillMap p) (h.1.left (Fin.last (p + 1))) *
          (framedMap g (fillMap p) h).1.right (pushLoop g p s) *
        (holedMap g (fillMap p) (h.1.left (Fin.last (p + 1))))⁻¹ := by
  have e : ∀ x, holedMap g (fillMap p) (h.1.right (s.1.1.right x)) =
      holedMap g (fillMap p) (h.1.right x) := fun x => by
    rw [← transportEnd_holedMap, holedMap_fill_apply s.2, transportEnd_holedMap]
  have c : ∀ y, h.1.right ((h⁻¹).1.left y) = (h.1.left y)⁻¹ := fun y => by
    have := congrArg (fun t : framedAut g (p + 1) => t.1.left y) (mul_inv_cancel h)
    exact eq_inv_of_mul_eq_one_right this
  simp only [pushLoop_apply, Subgroup.coe_mul, SemidirectProduct.mul_left, Pi.mul_apply,
    tupleAut_apply, SemidirectProduct.mul_right, MulAut.mul_apply, map_mul, e, c, map_inv,
    framedMap_right, transportEnd_holedMap]

/-- A map of holes keeping the last apart carries the kernel to the kernel. -/
theorem framedMap_addLast_mem {θ : Fin (q + 1) →o Fin (p + 1)} {s : framedAut g (p + 1)}
    (hs : s ∈ fillKernel g p) : framedMap g (addLastMap θ) s ∈ fillKernel g q := by
  rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, framedMap_comp, addLastMap_comp_fillMap,
    ← framedMap_comp, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hs, map_one]

/-- The loop is natural in the holes. -/
theorem pushLoop_addLast (θ : Fin (q + 1) →o Fin (p + 1)) (s : fillKernel g p) :
    pushLoop g q ⟨framedMap g (addLastMap θ) s.1, framedMap_addLast_mem s.2⟩ =
      holedMap g θ (pushLoop g p s) := by
  simp [pushLoop_apply, holedMap_holedMap, addLastMap_comp_fillMap]

/-! ### The twist about a hole -/

/-- The twist about the hole `k`: the identity with the loop of `k` as conjugator there. -/
def holeTwist (g p : ℕ) (k : Fin (p + 1)) : framedAut g p :=
  ⟨⟨Pi.mulSingle k (circle g p k), 1⟩, fun j => by
    by_cases h : j = k
    · subst h; simp [Pi.mulSingle_eq_same]
    · simp [Pi.mulSingle_eq_of_ne h]⟩

/-- The conjugators of a twist. -/
@[simp]
theorem holeTwist_left (k j : Fin (p + 1)) :
    (holeTwist g p k).1.left j =
      (Pi.mulSingle k (circle g p k) : Fin (p + 1) → holedGroup g p) j := rfl

/-- The automorphism of a twist is trivial. -/
@[simp]
theorem holeTwist_right (k : Fin (p + 1)) (x : holedGroup g p) :
    (holeTwist g p k).1.right x = x := rfl

/-- The twist about a hole commutes with every framed automorphism. -/
theorem commute_holeTwist (k : Fin (p + 1)) (s : framedAut g p) :
    Commute s (holeTwist g p k) := by
  refine framedAut_ext (fun j => ?_) fun x => by simp [MulAut.mul_apply]
  by_cases h : j = k
  · subst h
    simp [Pi.mulSingle_eq_same, s.2 j, mul_assoc]
  · simp [Pi.mulSingle_eq_of_ne h]

/-- A twist about the last hole dies on filling it. -/
theorem holeTwist_last_mem : holeTwist g (p + 1) (Fin.last (p + 1)) ∈ fillKernel g p :=
  framedAut_ext (fun j => by
    rw [framedMap_left, fillMap_apply, holeTwist_left, Pi.mulSingle_eq_of_ne
      (Fin.castSucc_lt_last j).ne, map_one]
    rfl) fun x => by simp [transportEnd]

/-- The twist about the last hole pushes along the trivial loop. -/
theorem pushLoop_holeTwist_last :
    pushLoop g p ⟨_, holeTwist_last_mem⟩ = 1 := by
  simp [pushLoop_apply, Pi.mulSingle_eq_same]

/-- The filling of a twist about another hole. -/
theorem framedMap_fill_holeTwist (k : Fin (p + 1)) :
    framedMap g (fillMap p) (holeTwist g (p + 1) k.castSucc) = holeTwist g p k :=
  framedAut_ext (fun j => by
    by_cases h : j = k
    · subst h
      rw [framedMap_left, fillMap_apply, holeTwist_left, Pi.mulSingle_eq_same,
        holedMap_fillMap_castSucc, holeTwist_left, Pi.mulSingle_eq_same]
    · simp [Pi.mulSingle_eq_of_ne h, Fin.castSucc_inj.not.2 h]) fun x => by simp [transportEnd]

/-- The powers of a twist about a hole. -/
theorem holeTwist_pow_left (k : Fin (p + 1)) (n : ℕ) :
    (holeTwist g p k ^ n).1.left k = circle g p k ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    simp [Pi.mulSingle_eq_same, ← ih]

end StableMappingClass.Closing
